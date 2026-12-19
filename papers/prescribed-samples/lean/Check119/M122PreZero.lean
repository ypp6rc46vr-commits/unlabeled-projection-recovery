import Check119.M122PreFlat
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
variable {K : Type} [Field K] [CharZero K] {D : ℕ} {A B : Idx → K[X]}

theorem flat (hd : 2 ≤ D) {r s t w : K[X]} {x : Fin (3*D+1) → K}
    (ix : AlgebraicIndependent ℚ x) (u : (r*s).natDegree ≤ D) (v : (t*w).natDegree ≤ D)
    (zeros : ∀ i,(pack r s t w).eval (x i) = 0) : pack r s t w = 0 := by
  by_contra nz
  have n : r*s*(t*w) ≠ 0 := fun e => nz (by rw [pack,e,zero_mul])
  obtain ⟨rs,tw⟩ := mul_ne_zero_iff.mp n
  obtain ⟨nr,ns⟩ := mul_ne_zero_iff.mp rs
  obtain ⟨nt,nw⟩ := mul_ne_zero_iff.mp tw
  let z := C r.leadingCoeff⁻¹
  let y := C s.leadingCoeff⁻¹
  have nz' : z ≠ 0 := C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr nr))
  have ny : y ≠ 0 := C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr ns))
  have n' : pack (r*z) (s*y) (t*y) (w*z) ≠ 0 := by
    rw [pack_scale];exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero nz' ny)) nz
  have bound := bound_pack (lead_monic nr) (lead_monic ns) ix n'
    (fun i => by change (pack (r*z) (s*y) (t*y) (w*z)).eval (x i) = 0; rw [pack_scale,eval_mul,zeros,mul_zero])
  rw [natDegree_mul nr ns] at u
  rw [natDegree_mul nt nw] at v
  simp only [lead,z,y,natDegree_mul nr nz',natDegree_mul nw nz',natDegree_mul ns ny,
    natDegree_mul nt ny,natDegree_C] at bound
  omega

theorem zero_pair (hd : 2 ≤ D) {x : Fin (3*D+1) → K} (ix : AlgebraicIndependent ℚ x)
    {a b u v : K[X]} (da : a.natDegree ≤ D) (du : u.natDegree ≤ D)
    (eq : a^2+b^2=u^2+v^2)
    (zeros : ∀ i, (a^2*b^2-u^2*v^2).eval (x i) = 0) :
    a^2*b^2-u^2*v^2 = 0 := by
  have id : a^2*b^2-u^2*v^2 = (a-u)*(a+u)*(b^2-u^2) := by
    calc
      _ = (a-u)*(a+u)*(b^2-u^2) + u^2*((a^2+b^2) - (u^2+v^2)) := by ring
      _ = _ := by rw [eq,sub_self,mul_zero,add_zero]
  by_cases nz : a-u = 0
  · rw [id,nz,zero_mul,zero_mul]
  have pr : (a-u)*(a+u) = (v-b)*(v+b) := by
    calc
      _ = (v-b)*(v+b) + ((a^2+b^2)-(u^2+v^2)) := by ring
      _ = _ := by rw [eq,sub_self,add_zero]
  obtain ⟨r,s,t,w,hr,hs,ht,hw⟩ := split_two _ _ _ _ pr nz
  have fac : pack r s t w = 4 * (a^2*b^2-u^2*v^2) := by
    rw [id,pack,←hr,←hs,←ht,←hw]
    ring
  have h1 : (r*s).natDegree ≤ D := by rw [←hr];exact (natDegree_sub_le ..).trans (max_le da du)
  have h2 : (t*w).natDegree ≤ D := by rw [←hs];exact (natDegree_add_le ..).trans (max_le da du)
  have f := flat hd ix h1 h2 (fun i => by rw [fac,eval_mul,zeros,mul_zero])
  rw [fac] at f
  exact (mul_eq_zero.mp f).resolve_left (by norm_num)

omit [CharZero K] in
theorem erase3 (A : Idx → K[X]) (nz : ∏ i,A i = 0) (nd : ∀ i,(A i).natDegree ≤ D) :
    ∃ a b : K[X], a.natDegree ≤ D ∧ ∑ i, sqs A i = a^2+b^2 ∧ pair (sqs A) = a^2*b^2 := by
  obtain ⟨i,_,z⟩ := prod_eq_zero_iff.mp nz
  fin_cases i
  · refine ⟨A 1,A 2,nd _,?_⟩
    change A 0 = 0 at z
    simp [sqs,pair,Idx,Fin.sum_univ_succ,z]
  · refine ⟨A 0,A 2,nd _,?_⟩
    change A 1 = 0 at z
    simp [sqs,pair,Idx,Fin.sum_univ_succ,z,mul_comm]
  · refine ⟨A 0,A 1,nd _,?_⟩
    change A 2 = 0 at z
    simp [sqs,pair,Idx,Fin.sum_univ_succ,z]

theorem zero (hd : 2 ≤ D) {x : Fin (3*D+1) → K} (ix : AlgebraicIndependent ℚ x)
    (nd : ∀ i,(A i).natDegree ≤ D) (md : ∀ i,(B i).natDegree ≤ D)
    (na : ∏ i,A i=0) (nb : ∏ i,B i=0)
    (s : ∑ i, sqs A i = ∑ i, sqs B i) (zeros : ∀ i,(diff A B).eval (x i) = 0) :
    diff A B = 0 := by
  obtain ⟨a,b,da,sa,pa⟩ := erase3 A na nd
  obtain ⟨u,v,du,su,pu⟩ := erase3 B nb md
  rw [sa,su] at s
  simp only [diff,delta,pa,pu] at zeros ⊢
  exact zero_pair hd ix da du s zeros
end M122Pre
#print axioms M122Pre.flat
#print axioms M122Pre.zero_pair
#print axioms M122Pre.zero

import Check119.Cyclic122Range
noncomputable section
namespace Cyclic122
open Polynomial Module Finset M122Pre M122Jac M122Low
variable {F : Family} {T G : Finset ℝ} {D : ℕ} {A B : Idx → Pol}

def Packed (D : ℕ) (P : Pol) :=
  ∃ l s : ℕ,l+s ≤ D ∧ ∃ p q u v : Pol,p.natDegree ≤ l ∧ q.natDegree ≤ l ∧
    u.natDegree ≤ s ∧ v.natDegree ≤ s ∧ four p q * four u v ≠ 0 ∧
      four p q * four u v = -(4 * P)

theorem pair_factor
    {a b u v : Pol} (da : a.natDegree ≤ D) (db : b.natDegree ≤ D)
    (du : u.natDegree ≤ D) (dv : v.natDegree ≤ D) (eq : a^2+b^2=u^2+v^2)
    (n : a^2*b^2-u^2*v^2 ≠ 0) : Packed D (a^2*b^2-u^2*v^2) := by
  have id : a^2*b^2-u^2*v^2 = (a-u)*(a+u)*(b^2-u^2) := by
    calc
      _ = (a-u)*(a+u)*(b^2-u^2) + u^2*((a^2+b^2) - (u^2+v^2)) := by ring
      _ = _ := by rw [eq,sub_self,mul_zero,add_zero]
  by_cases nz : a-u = 0
  · exact (n (by rw [id,nz,zero_mul,zero_mul])).elim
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
  have h3 : (r*t).natDegree ≤ D := by rw [←ht];exact (natDegree_sub_le ..).trans (max_le dv db)
  have h4 : (s*w).natDegree ≤ D := by rw [←hw];exact (natDegree_add_le ..).trans (max_le dv db)
  have d : four r w * four s t = -(4 * (a^2*b^2-u^2*v^2)) := by rw [←fac];unfold pack four;ring
  have n' : four r w * four s t ≠ 0 := by rw [d];exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) n)
  obtain ⟨l,h⟩ := mul_ne_zero_iff.mp n'
  simp only [four,mul_ne_zero_iff] at l h
  rw [natDegree_mul l.1.1.1 h.1.1.1] at h1
  rw [natDegree_mul h.1.1.2 l.1.1.2] at h2
  rw [natDegree_mul l.1.1.1 h.1.1.2] at h3
  rw [natDegree_mul h.1.1.1 l.1.1.2] at h4
  exact ⟨max r.natDegree w.natDegree,max s.natDegree t.natDegree,by omega,r,w,s,t,
    le_max_left ..,le_max_right ..,le_max_left ..,le_max_right ..,n',d⟩

theorem erase_three (A : Idx → Pol) (nz : ∏ i,A i = 0) (nd : ∀ i,(A i).natDegree ≤ D) :
    ∃ a b : Pol, a.natDegree ≤ D ∧ b.natDegree ≤ D ∧ ∑ i, sqs A i = a^2+b^2 ∧ pair (sqs A) = a^2*b^2 := by
  obtain ⟨i,_,z⟩ := prod_eq_zero_iff.mp nz
  fin_cases i
  · refine ⟨A 1,A 2,nd _,nd _,?_⟩
    change A 0 = 0 at z
    simp [sqs,pair,Idx,Fin.sum_univ_succ,z]
  · refine ⟨A 0,A 2,nd _,nd _,?_⟩
    change A 1 = 0 at z
    simp [sqs,pair,Idx,Fin.sum_univ_succ,z,mul_comm]
  · refine ⟨A 0,A 1,nd _,nd _,?_⟩
    change A 2 = 0 at z
    simp [sqs,pair,Idx,Fin.sum_univ_succ,z]

theorem factor
    (nd : ∀ i,(A i).natDegree ≤ D) (md : ∀ i,(B i).natDegree ≤ D)
    (na : ∏ i,A i=0) (nb : ∏ i,B i=0)
    (s : ∑ i, sqs A i = ∑ i, sqs B i) (nz : diff A B ≠ 0) : Packed D (diff A B) := by
  obtain ⟨a,b,da,db,sa,pa⟩ := erase_three A na nd
  obtain ⟨u,v,du,dv,su,pu⟩ := erase_three B nb md
  rw [sa,su] at s
  simp only [diff,delta,pa,pu] at nz ⊢
  exact pair_factor da db du dv s nz

theorem center_cases {k : ℕ} {P : Pol} (preset : Preset F T G) (hd : 2 ≤ D) (hk : 1 ≤ k)
    (m : 3*D+k ≤ T.card) (pack : Packed D P) (zeros : ∀ x ∈ T,eval x P=0) :
    T.card+3*G.card ≤ 4*D ∨ Certificate D k (T \ G) := by
  obtain ⟨l,s,ds,p,q,u,v,dp,dq,du,dv,nz,d⟩ := pack
  exact range_split preset hd hk ds m dp dq du dv nz
    (fun x hx => by rw [d,eval_neg,eval_mul,zeros x hx,mul_zero,neg_zero])

theorem center {k : ℕ} (preset : Preset F T G) (hd : 2 ≤ D) (hk : 1 ≤ k) (ku : k ≤ D)
    (m : 3*D+k ≤ T.card) (f : T.card-G.card < cutoff D k)
    (nd : ∀ i,(A i).natDegree ≤ D) (md : ∀ i,(B i).natDegree ≤ D)
    (na : ∏ i,A i=0) (nb : ∏ i,B i=0)
    (s : ∑ i, sqs A i = ∑ i, sqs B i) (zeros : ∀ x ∈ T,(diff A B).eval x = 0) :
    diff A B = 0 := by
  by_contra nz
  exact range_bound preset hk ku m f
    (center_cases preset hd hk m (factor nd md na nb s nz) zeros)
end Cyclic122
#print axioms Cyclic122.factor
#print axioms Cyclic122.center_cases
#print axioms Cyclic122.center

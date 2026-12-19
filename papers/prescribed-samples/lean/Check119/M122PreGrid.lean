import Check119.M122JacEnd
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.GCDMonoid.Basic
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
variable {K : Type} [Field K]

theorem split_two (x y u v : K[X]) (eq : x*y=u*v) (nz : x ≠ 0) :
    ∃ r s t w : K[X], x = r*s ∧ y=t*w ∧ u=r*t ∧ v=s*w := by
  classical
  obtain ⟨r,s,⟨t,eu⟩,⟨w,ev⟩,ex⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show x ∣ u*v from ⟨y,eq.symm⟩)
  refine ⟨r,s,t,w,ex, mul_left_cancel₀ nz ?_,eu,ev⟩
  rw [eq,eu,ev,ex];ring

theorem peel (x : K[X]) (b : Idx → K[X]) (dv : x ∣ ∏ j,b j) :
    ∃ p q : Idx → K[X], x = ∏ j,p j ∧ ∀ j, b j = p j * q j := by
  classical
  simp [Idx,Fin.prod_univ_succ] at dv
  obtain ⟨r,s,⟨u,hu⟩,hs,e⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨t,w,⟨v,hv⟩,⟨a,ha⟩,f⟩ := exists_dvd_and_dvd_of_dvd_mul hs
  refine ⟨![r,t,w],![u,v,a],?_,?_⟩
  · simp [Idx,Fin.prod_univ_succ,e,f]
  · intro j;fin_cases j
    · exact hu
    · exact hv
    · exact ha

theorem grid (A B : Idx → K[X]) (eq : ∏ i,A i=∏ j,B j) (na : ∀ i,A i ≠ 0) :
    ∃ f : Grid K[X], (∀ i,A i = ∏ j,f i j) ∧ (∀ j,B j=∏ i,f i j) := by
  have e : A 0 * (A 1 * A 2) = ∏ j,B j := by simpa [Idx,Fin.prod_univ_succ] using eq
  obtain ⟨p,q,hp,hq⟩ := peel (A 0) B ⟨_,e.symm⟩
  have r : A 1 * A 2 = ∏ j,q j := by
    apply mul_left_cancel₀ (na 0)
    rw [e,hp,←prod_mul_distrib]
    exact prod_congr rfl (fun j _ => hq j)
  obtain ⟨u,v,hu,hv⟩ := peel (A 1) q ⟨_,r.symm⟩
  have s : A 2 = ∏ j,v j := by
    apply mul_left_cancel₀ (na 1)
    rw [r,hu,←prod_mul_distrib]
    exact prod_congr rfl (fun j _ => hv j)
  refine ⟨![p,u,v],?_,?_⟩
  · intro i;fin_cases i
    · exact hp
    · exact hu
    · exact s
  · intro j; simp [Idx,Fin.prod_univ_succ,hq,hv]
def lead (p : K[X]) := p * C (p.leadingCoeff)⁻¹
theorem lead_monic {p : K[X]} (nz : p ≠ 0) : (lead p).Monic := monic_mul_leadingCoeff_inv nz
theorem lead_split {p : K[X]} (nz : p ≠ 0) : C p.leadingCoeff * lead p = p := by
  rw [lead,mul_left_comm,←map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr nz),map_one,mul_one]
theorem lead_degree {p : K[X]} (nz : p ≠ 0) : (lead p).natDegree = p.natDegree := by
  rw [lead,natDegree_mul nz (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr nz))),
    natDegree_C,add_zero]

theorem norm_entry (z : K) (f : Idx → K[X]) (nz : ∀ i,f i ≠ 0) :
    entry (z*(∏ i,f i).leadingCoeff) (fun i => lead (f i)) = C z * ∏ i,f i := by
  rw [entry,map_mul,mul_assoc,leadingCoeff_prod,map_prod,← prod_mul_distrib]
  simp [lead_split (nz _)]

def sqs (A : Idx → K[X]) := fun i => A i ^ 2
def diff (A B : Idx → K[X]) := delta (sqs A) (sqs B)
theorem prepare {A B : Idx → K[X]} {D : ℕ} (eq : ∏ i,A i=∏ j,B j) (nz : ∏ i,A i ≠ 0)
    (nd : ∀ i, (A i).natDegree = D) (md : ∀ i, (B i).natDegree = D)
    (s : ∑ i, sqs A i = ∑ i, sqs B i) (bad : diff A B ≠ 0) :
    ∃ (e : Grid ℕ) (a b : Idx → K) (h : Grid K[X]) (z : K[X]),
      Input D e a b h ∧ delta (rows a h) (rows b (M122Jac.flip h)) = z * diff A B := by
  have na (i) := prod_ne_zero_iff.mp nz i (mem_univ _)
  obtain ⟨f,fa,fb⟩ := grid A B eq na
  have nf (i j) : f i j ≠ 0 := prod_ne_zero_iff.mp (by rw [←fa];exact na _) j (mem_univ _)
  let h := fun i j => lead (f i j)
  let e := fun i j => (f i j).natDegree
  let z := (A 0).leadingCoeff⁻¹
  have nlead (i) := leadingCoeff_ne_zero.mpr (na i)
  have zn : z ≠ 0 := inv_ne_zero (nlead 0)
  let a := fun i => z*(A i).leadingCoeff
  let b := fun i => z*(B i).leadingCoeff
  have ar : rows a h = fun i => (C z)^2 * sqs A i := by
    funext i
    simp only [rows,a,h,sqs,fa i,norm_entry z (f i) (nf i),mul_pow]
  have br : rows b (M122Jac.flip h) = fun j => (C z)^2 * sqs B j := by
    funext j
    change entry (z * (B j).leadingCoeff) (fun i => lead (f i j)) ^ 2 = C z ^ 2 * (B j)^2
    rw [fb j, norm_entry z (fun i => f i j) (fun i => nf i j),mul_pow]
  have de : delta (rows a h) (rows b (M122Jac.flip h)) = ((C z)^2)^2 * diff A B := by
    rw [ar,br,M122Low.split];rfl
  refine ⟨e,a,b,h,_,?_,de⟩
  constructor
  · intro i
    rw [←nd i,fa,natDegree_prod _ _ (fun j _ => nf i j)]
  · intro j
    rw [←md j,fb,natDegree_prod _ _ (fun i _ => nf i j)]
  · exact fun i j => lead_monic (nf i j)
  · exact fun i j => lead_degree (nf i j)
  · exact inv_mul_cancel₀ (nlead 0)
  · simp only [a,b,prod_mul_distrib,← leadingCoeff_prod,eq]
  · exact prod_ne_zero_iff.mpr fun i _ => mul_ne_zero zn (nlead i)
  · rw [ar,br,←Finset.mul_sum,←Finset.mul_sum,s]
  · rw [de];exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (C_ne_zero.mpr zn))) bad
end M122Pre
#print axioms M122Pre.split_two
#print axioms M122Pre.grid
#print axioms M122Pre.prepare

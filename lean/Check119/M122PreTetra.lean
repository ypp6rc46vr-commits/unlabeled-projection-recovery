import Check119.M122PreGrid
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
variable {R : Type} [CommRing R]

abbrev Four := Fin 4
def centered (p : Four → R) (i : Four) := 4*p i - ∑ j,p j
def tetra (p : Four → R) : Idx → R :=
  ![p 0+p 1-p 2-p 3,p 0+p 2-p 1-p 3,p 0+p 3-p 1-p 2]
def signed (a : Idx → R) : Four → R :=
  ![a 0+a 1+a 2,a 0-a 1-a 2,a 1-a 2-a 0,a 2-a 0-a 1]

theorem signs (p : Four → R) : centered p = signed (tetra p) := by
  funext i
  fin_cases i <;> simp [centered,Four,Fin.sum_univ_succ,signed,tetra] <;> ring

variable {K : Type} [Field K]
def S (a : Idx → K[X]) := ∑ j,sqs a j
def T (a : Idx → K[X]) := pair (sqs a)
def U (a : Idx → K[X]) := ∏ j,a j
theorem moment2 (a : Idx → K[X]) :
    (∑ i, signed a i ^ 2) = 4*S a := by
  simp [Four,Idx,Fin.sum_univ_succ,signed,S,sqs];ring

theorem moment3 (a : Idx → K[X]) :
    (∑ i, signed a i ^ 3) = 24*U a := by
  simp [Four,Idx,Fin.sum_univ_succ,Fin.prod_univ_succ,signed,U];ring

theorem constant (a : Idx → K[X]) :
    (∏ i, signed a i) = (S a)^2 - 4*T a := by
  simp [Four,Idx,Fin.sum_univ_succ,Fin.prod_univ_succ,signed,S,sqs,T,pair];ring

theorem quartic (a : Idx → K[X]) :
    (∏ i, (X - C (signed a i))) =
    X^4 - 2*C (S a)*X^2 - 8*C (U a)*X + C ((S a)^2 - 4*T a) := by
  simp [Four,Idx,Fin.sum_univ_succ,Fin.prod_univ_succ,signed,S,sqs,T,U,pair,map_ofNat];ring

theorem recover {p q : Four → K[X]} (h : (∏ i,(X - C (p i))) = ∏ i,(X - C (q i))) :
    ∃ g : Equiv.Perm Four, ∀ i,p i=q (g i) := by
  classical
  have root (a : Four → K[X]) :
      (∏ i, (X - C (a i))).roots = univ.val.map a := by
    rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
    simp_rw [roots_X_sub_C,Multiset.bind_singleton]
  have r := (root p).symm.trans ((congrArg Polynomial.roots h).trans (root q))
  have cnt (x : K[X]) : Fintype.card {i // p i = x} = Fintype.card {i // q i = x} := by
    have z := congrArg (Multiset.count x) r
    simpa only [←Finset.card_def,Multiset.count_map,←Finset.filter_val,eq_comm (a:=x),Fintype.card_subtype] using z
  let a (x) := Fintype.equivOfCardEq (cnt x)
  let g := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv q))
  exact ⟨g,fun i => (a (p i) ⟨i,rfl⟩).property.symm⟩

theorem match_all [CharZero K] {p q : Four → K[X]} (h : ∑ i,p i=∑ i,q i)
    (hs : S (tetra p) = S (tetra q)) (hu : U (tetra p) = U (tetra q))
    (ht : diff (tetra p) (tetra q) = 0) :
    ∃ g : Equiv.Perm Four, ∀ i,p i=q (g i) := by
  have t : T (tetra p) = T (tetra q) := sub_eq_zero.mp ht
  have eq : (∏ i,(X-C (centered p i))) = ∏ i,(X-C (centered q i)) := by
    rw [signs,signs,quartic,quartic,hs,hu,t]
  obtain ⟨g,hg⟩ := recover eq
  refine ⟨g,fun i => ?_⟩
  have hi := hg i
  rw [centered,centered,h] at hi
  exact mul_left_cancel₀ (by norm_num : (4 : K[X]) ≠ 0) (sub_left_inj.mp hi)
end M122Pre
#print axioms M122Pre.signs
#print axioms M122Pre.moment2
#print axioms M122Pre.moment3
#print axioms M122Pre.constant
#print axioms M122Pre.quartic
#print axioms M122Pre.recover
#print axioms M122Pre.match_all

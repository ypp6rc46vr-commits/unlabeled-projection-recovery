import Check119.Cyclic122Flag
import Mathlib.RingTheory.Localization.Module
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset
open scoped Classical
variable {I J : Type} [Fintype J] {c : J → Col I}
theorem independent_columns (u : ∀ j,Bound (c j).2 (c j).1)
    (h : LinearIndependent ℝ (fun j => lead (c j))) :
    LinearIndependent Pol (fun j => (c j).2) := by
  rw [Fintype.linearIndependent_iff]
  intro a e i
  by_contra ne
  let S := univ.filter (fun j => a j ≠ 0)
  obtain ⟨k,hk,m⟩ := S.exists_max_image (fun j => (a j).natDegree+(c j).1)
    ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  let n := (a k).natDegree+(c k).1
  let b (j : J) := (a j).coeff (n-(c j).1)
  have t (j : J) (x : I) : (a j * (c j).2 x).coeff n = b j * lead (c j) x := by
    by_cases z : a j = 0
    · simp [z,b]
    have l : (a j).natDegree+(c j).1 ≤ n := m _ (mem_filter.mpr ⟨mem_univ _,z⟩)
    exact (congrArg (Polynomial.coeff (a j * (c j).2 x))
      (show n=n-(c j).1+(c j).1 by omega)).trans
      (coeff_mul_add_eq_of_natDegree_le (by omega) (u j x))
  have z : ∑ j,b j • lead (c j) = 0 := by
    funext x
    have a := congrArg (fun v : I → Pol => (v x).coeff n) e
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,finset_sum_coeff,t,Pi.zero_apply,coeff_zero] using a
  have w := Fintype.linearIndependent_iff.mp h b z k
  simp only [b,n,Nat.add_sub_cancel] at w
  exact (mem_filter.mp hk).2 (leadingCoeff_eq_zero.mp w)

abbrev FF := FractionRing Pol
def castV (x : I → Pol) : I → FF := fun i => algebraMap Pol FF (x i)
theorem rational_columns {v : J → I → Pol} (h : LinearIndependent Pol v) :
    LinearIndependent FF (fun j => castV (v j)) := by
  rw [←LinearIndependent.iff_fractionRing Pol FF,Fintype.linearIndependent_iff]
  intro a e
  apply Fintype.linearIndependent_iff.mp h a
  funext i
  apply IsFractionRing.injective Pol FF
  have r := congrFun e i
  simp only [sum_apply,Pi.smul_apply,Pi.zero_apply] at r ⊢
  simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_zero,map_sum,map_mul,
    Algebra.smul_def,castV] using r

def liftsFamily (c : J → Col I) (d : ℕ) :
    (Σ j : J,Fin (d+1-(c j).1)) → I → Pol :=
  fun p => (X : Pol)^p.2.val • (c p.1).2
def box (c : J → Col I) (d : ℕ) := span ℝ (Set.range (liftsFamily c d))
instance finite_box (c : J → Col I) (d : ℕ) : FiniteDimensional ℝ (box c d) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range (liftsFamily c d))
theorem box_bound {d : ℕ} (u : ∀ j,(c j).1 ≤ d) :
    finrank ℝ (box c d) + ∑ j,(c j).1 ≤ Fintype.card J*(d+1) := by
  have h := finrank_range_le_card (liftsFamily c d) (R:=ℝ)
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  apply (Nat.add_le_add_right h _).trans
  rw [←sum_add_distrib]
  simp [show ∀ j,d+1-(c j).1+(c j).1=d+1 from fun j => Nat.sub_add_cancel ((u j).trans (by omega))]

theorem columns [Fintype I] (M : Submodule Pol (I → Pol)) (d : ℕ) :
    ∃ (r : ℕ) (c : Fin r → Col I),(∀ j,c j ∈ pool M d) ∧
      LinearIndependent FF (fun j => castV (c j).2) ∧
      (∀ x ∈ M, Bound x d → x ∈ box c d) ∧
      finrank ℝ (box c d) + ∑ j,(c j).1 ≤ r*(d+1) := by
  obtain ⟨B,b,l,s⟩ := flag M d
  letI : Finite B := LinearIndependent.finite l
  letI : Fintype B := Fintype.ofFinite B
  let e := (Fintype.equivFin B).symm
  let c := fun j => (e j).val
  have u (j) : c j ∈ pool M d := b (e j).property
  refine ⟨_,c,u,rational_columns (independent_columns (c:=c) (fun j => (u j).2.2)
    (LinearIndependent.comp l e e.injective)),?_,by simpa using box_bound (c:=c) (fun j => (u j).1)⟩
  intro x m a
  apply span_mono _ (flag_span b s x m a)
  rintro _ ⟨y,f,k,t,rfl⟩
  obtain ⟨j,h⟩ := e.surjective ⟨y,f⟩
  have z : c j = y := congrArg Subtype.val h
  exact ⟨⟨j,⟨k,by rw [z];omega⟩⟩,by simp [liftsFamily,z]⟩
end Cyclic122
#print axioms Cyclic122.independent_columns
#print axioms Cyclic122.rational_columns
#print axioms Cyclic122.box_bound
#print axioms Cyclic122.columns

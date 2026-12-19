import Check119.Cyclic122Tangent
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule LinearMap
open scoped Classical
abbrev V := Six FF
def form : LinearMap.BilinForm FF V where
  toFun v := { toFun := gram v
               map_add' := add_r v
               map_smul' := fun t b => smul_r v b t }
  map_add' v w := by apply LinearMap.ext;intro x;exact add_l v w x
  map_smul' t v := by apply LinearMap.ext;intro x;exact smul_l v x t

theorem refl : form.IsRefl := by
  intro v w e
  exact (sym w v).trans e

theorem nondeg : form.Nondegenerate := by
  intro v h
  change ∀ n,gram v n = 0 at h
  funext i
  fin_cases i
  all_goals
    first
    | simpa [gram,Pi.single_apply] using h (Pi.single 0 1)
    | simpa [gram,Pi.single_apply] using h (Pi.single 1 1)
    | simpa [gram,Pi.single_apply] using h (Pi.single 2 1)
    | simpa [gram,Pi.single_apply] using h (Pi.single 3 1)
    | simpa [gram,Pi.single_apply] using h (Pi.single 4 1)
    | simpa [gram,Pi.single_apply] using h (Pi.single 5 1)

theorem gram_cast (a b : Six Pol) : gram (castV a) (castV b) = algebraMap Pol FF (gram a b) := by
  simp [gram,castV]

variable {J : Type} {v : J → Six Pol} {a : Six Pol}
theorem cast_span (h : a ∈ span Pol (Set.range v)) :
    castV a ∈ span FF (Set.range (fun i => castV (v i))) := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact subset_span (Set.mem_range_self i)
  | zero => simp [show castV (0 : Six Pol) = 0 by ext;simp [castV]]
  | add x y _ _ p q =>
    rw [show castV (x+y)=castV x+castV y by ext;simp [castV]]
    exact add_mem p q
  | smul t x _ p =>
    rw [show castV (t • x)=(algebraMap Pol FF t) • castV x by ext;simp [castV]]
    exact smul_mem _ _ p

theorem cast_perp (h : ∀ j,gram a (v j)=0) :
    castV a ∈ form.orthogonal (span FF (Set.range (fun i => castV (v i)))) := by
  intro x hx
  change form x (castV a)=0
  induction hx using Submodule.span_induction with
  | mem x h' =>
    obtain ⟨i,rfl⟩ := h'
    rw [show form (castV (v i)) (castV a) = _ from gram_cast (v i) a,sym,h,map_zero]
  | zero => simp
  | add x y _ _ p q => rw [map_add,add_apply,p,q,add_zero]
  | smul t x _ p => rw [map_smul,smul_apply,p,smul_zero]

theorem orth_dim (W : Submodule FF V) : finrank FF (form.orthogonal W) = 6-finrank FF W := by
  rw [LinearMap.BilinForm.finrank_orthogonal nondeg refl,finrank_pi,Fintype.card_fin]

theorem two_perp {a n : V} {W : Submodule FF V}
    (ha : a ∈ W) (hn : n ∈ form.orthogonal W) (hh : a ∈ form.orthogonal W)
    (na : a ≠ 0) (nn : gram n n ≠ 0) :
    1 ≤ finrank FF W ∧ finrank FF W ≤ 4 ∧
    (finrank FF W=4 → W ⊓ form.orthogonal W = span FF {a}) := by
  have rank : 1 ≤ finrank FF W := by
    rw [←finrank_span_singleton (K:=FF) na]
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr ha)
  have m : (W ⊓ form.orthogonal W : Submodule FF V) < form.orthogonal W := by
    refine lt_of_le_not_ge inf_le_right (fun t => nn ?_)
    exact hn _ (t hn).1
  have u : span FF {a} ≤ W ⊓ form.orthogonal W := (span_singleton_le_iff_mem _ _).mpr ⟨ha,hh⟩
  have l := finrank_lt_finrank_of_lt m
  rw [orth_dim] at l
  have b := finrank_mono u
  rw [finrank_span_singleton na] at b
  refine ⟨rank,by omega,fun r => (eq_of_le_of_finrank_le u ?_).symm⟩
  rw [finrank_span_singleton na];omega
end Cyclic122
#print axioms Cyclic122.nondeg
#print axioms Cyclic122.cast_span
#print axioms Cyclic122.cast_perp
#print axioms Cyclic122.two_perp

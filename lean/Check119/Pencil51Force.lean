import Check119.P50Two
import Check119.F51PlaneUpper
import Check119.P51Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
set_option maxHeartbeats 950000
namespace Pencil51
noncomputable section
open P50 F51Plane Two122 Finset
variable {I : Type} [Fintype I] {V : I × Fin 3 → ℝ} {Z : H → Vec 3} {U : Submodule ℝ (Vec 3)}

open Submodule Module

def orth (V : I × Fin 3 → ℝ) (i : I) (x : Vec 3) := ∑ j,x j * V (i,j)

omit [Fintype I] in
theorem rayZero {i : I} {x y : Vec 3} (r : Ray x y) : orth V i x = 0 ↔ orth V i y = 0 := by
  obtain ⟨a,n,rfl⟩ := r
  simp only [orth,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,mul_eq_zero,n,false_or]

omit [Fintype I] in
theorem sep (j : H → I) (unique : ∀ a k,orth V (j a) (Z k)=0 ↔ k=a)
    {a b : H} (ne : a ≠ b) : ¬ Ray (Z a) (Z b) := by
  intro r
  exact ne ((unique b a).mp ((rayZero r).mpr ((unique b b).mpr rfl)))

theorem uniqueRow (alg : AlgebraicIndependent ℚ V) (m : 7 ≤ Fintype.card I)
    (dim : finrank ℝ U ≤ 2) (nz : ∀ j,Z j ≠ 0) (sub : ∀ j,Z j ∈ U)
    (g : I → H) (z : ∀ i,orth V i (Z (g i))=0) (a : H) :
    ∃ i, ∀ k,orth V i (Z k)=0 ↔ k=a := by
  by_contra bad
  have miss (i) : ∃ k : {k : H // k ≠ a},orth V i (Z k)=0 := by
    by_contra! u
    apply bad
    have e : g i = a := Classical.byContradiction fun n => u ⟨g i,n⟩ (z i)
    refine ⟨i,fun k => ⟨fun h => Classical.byContradiction fun n => u ⟨k,n⟩ h,?_⟩⟩
    intro h;rw [h,← e];exact z i
  choose f hf using miss
  let K := {k : H // k ≠ a}
  have c : Fintype.card K = 4 := by
    rw [Fintype.card_subtype_compl (fun k => k=a),Fintype.card_subtype_eq,Fintype.card_fin]
  let e : K ≃ Fin 4 := Fintype.equivOfCardEq (by simp [c])
  let W (t : Fin 4) := Z (e.symm t)
  have s : span ℝ (Set.range W) ≤ U := span_le.mpr (by rintro _ ⟨t,rfl⟩;exact sub _)
  have h := Two122.bound V alg W (fun _ => nz _) ((finrank_mono s).trans dim)
    (fun i => e (f i)) (fun i => by simpa only [W,e.symm_apply_apply] using hf i)
  omega

theorem planeSpan {x y : Vec 3} (dim : finrank ℝ U ≤ 2) (sx : x ∈ U) (sy : y ∈ U)
    (nx : x≠0) (ny : y≠0) (n : ¬ Ray y x) :
    U = span ℝ ({x,y} : Set (Vec 3)) := by
  have lt : span ℝ {x} < span ℝ ({x,y} : Set (Vec 3)) := by
    refine lt_iff_le_not_ge.mpr ⟨span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)),?_⟩
    intro h
    exact n ((ray_mem ny).mpr (h (subset_span (by simp))))
  have t := finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton nx] at t
  exact (eq_of_le_of_finrank_le (span_le.mpr (Set.insert_subset_iff.mpr ⟨sx,Set.singleton_subset_iff.mpr sy⟩)) (by omega)).symm

omit [Fintype I] in
theorem forceRay (dim : finrank ℝ U ≤ 2) (nz : ∀ j,Z j ≠ 0) (sub : ∀ j,Z j ∈ U)
    {i : I} {a : H} (un : ∀ k,orth V i (Z k)=0 ↔ k=a)
    {x : Vec 3} (n : x ≠ 0) (mem : x ∈ U) (zero : orth V i x = 0) : Ray x (Z a) := by
  by_contra h
  obtain ⟨b,ne⟩ := exists_ne a
  have p := sub b
  rw [planeSpan dim (sub a) mem (nz a) n h] at p
  obtain ⟨c,d,e⟩ := mem_span_pair.mp p
  apply ne
  rw [← un]
  have z := (un a).mpr rfl
  rw [← e]
  simp only [orth,Pi.smul_apply,Pi.add_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,
    ←mul_sum] at z zero ⊢
  simp [z,zero]

end
end Pencil51
#print axioms Pencil51.rayZero
#print axioms Pencil51.sep
#print axioms Pencil51.uniqueRow
#print axioms Pencil51.planeSpan
#print axioms Pencil51.forceRay

import Check119.Ent50Super
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Powerset
namespace Ent50
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]
variable {V : Type} [AddCommGroup V] [Module ℝ V] (X : I → V)

def rel (W : Submodule ℝ V) : Setoid I where
  r i j := X i-X j ∈ W
  iseqv := by
    refine ⟨fun i => by simp,fun {i j} h => ?_,fun {i j k} hx hy => ?_⟩
    · simpa using W.neg_mem h
    · simpa using W.add_mem hx hy

def f (W : Submodule ℝ V) := mass (rel X W) - mass (rel X ⊥)

omit [Fintype I] in
theorem rel_mono : Monotone (rel X) := fun _ _ le => Setoid.le_def.mpr fun h => le h

omit [Fintype I] in
theorem rel_bot (i j) : (rel X ⊥).r i j ↔ X i=X j := by simp [rel,sub_eq_zero]

omit [Fintype I] in
theorem rel_inf (A B : Submodule ℝ V) : rel X (A⊓B) = rel X A ⊓ rel X B := by
  ext i j
  rfl

theorem f_finite : (Set.range (f X)).Finite := by
  let t := fun r : I → Finset I =>
    (∑ i, Real.logb 2 ((r i).card:ℝ)) / Fintype.card I - mass (rel X ⊥)
  apply (Set.finite_range t).subset
  rintro _ ⟨W,rfl⟩
  exact ⟨cell (rel X W),rfl⟩

theorem f_zero : f X ⊥=0 := sub_self _

theorem f_mono : Monotone (f X) := fun _ _ le =>
  sub_le_sub (mass_mono (rel_mono X le)) le_rfl

theorem f_super (A B : Submodule ℝ V) : f X A + f X B ≤ f X (A⊓B) + f X (A⊔B) := by
  have h := mass_super _ _ (rel X (A⊔B)) (rel_mono X le_sup_left) (rel_mono X le_sup_right)
  unfold f
  rw [rel_inf]
  linarith

variable [Nonempty I]

theorem f_le (W : Submodule ℝ V) : f X W ≤ Real.logb 2 (Fintype.card I) :=
  (sub_le_self _ (mass_nonneg _)).trans (mass_le _)

theorem f_top : f X ⊤ = Real.logb 2 (Fintype.card I) - mass (rel X ⊥) := by
  have e (i) : size (rel X ⊤) i = Fintype.card I := by simp [size,cell,rel]
  unfold f
  congr 1
  apply mul_right_cancel₀ (count_pos I).ne'
  rw [mass_mul]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,mul_comm]

end
end Ent50
#print axioms Ent50.rel_mono
#print axioms Ent50.rel_bot
#print axioms Ent50.rel_inf
#print axioms Ent50.f_finite
#print axioms Ent50.f_zero
#print axioms Ent50.f_mono
#print axioms Ent50.f_super
#print axioms Ent50.f_le
#print axioms Ent50.f_top

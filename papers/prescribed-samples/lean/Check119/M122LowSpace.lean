import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
open Polynomial Module Submodule
noncomputable section
namespace M122Low
variable {K : Type} [Field K]
def common (g : K[X]) (a : ℕ) := (degreeLT K (a+1)).map (LinearMap.mulLeft K g)
theorem mem_common {g p : K[X]} {a : ℕ} :
    p ∈ common g a ↔ ∃ q : K[X], q.natDegree ≤ a ∧ g*q = p := by
  unfold common
  rw [Submodule.mem_map]
  have iff (q : K[X]) : q ∈ degreeLT K (a+1) ↔ q.natDegree ≤ a := by
    rw [mem_degreeLT]
    by_cases z : q = 0
    · simp only [z,degree_zero,natDegree_zero,Nat.zero_le,iff_true]; exact WithBot.bot_lt_coe _
    · rw [← natDegree_lt_iff_degree_lt z];omega
  simp only [iff]; rfl

theorem common_dim {g : K[X]} (hg : g ≠ 0) (a : ℕ) :
    finrank K (common g a) = a+1 := by
  have inj : Function.Injective (LinearMap.mulLeft K g) := fun _ _ h => mul_left_cancel₀ hg h
  unfold common
  rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq,
    (degreeLTEquiv K (a+1)).finrank_eq,finrank_pi,Fintype.card_fin]

def axis (J : Submodule K K[X]) := J ⊓ J.comap (LinearMap.mulRight K X)
theorem axis_mem {J : Submodule K K[X]} {g : K[X]} :
    g ∈ axis J ↔ g ∈ J ∧ g*X ∈ J := Iff.rfl

variable {J : Submodule K K[X]} [FiniteDimensional K J]
theorem intersection (low : finrank K J ≤ 3) (h : 2 ≤ finrank K (axis J)) :
    ∃ g : K[X], g ≠ 0 ∧ g ∈ axis J ∧ g*X ∈ axis J := by
  let T := LinearMap.mulRight K (X : K[X])
  have inj : Function.Injective T := fun _ _ e => mul_right_cancel₀ X_ne_zero e
  have sub : axis J ≤ J := inf_le_left
  letI : FiniteDimensional K (axis J) := Submodule.finiteDimensional_of_le sub
  have sub' : (axis J).map T ≤ J := by
    rintro _ ⟨g,hg,rfl⟩
    exact (axis_mem.mp hg).2
  have upper := (Submodule.finrank_mono (sup_le sub sub')).trans low
  have dim := finrank_sup_add_finrank_inf_eq (axis J) ((axis J).map T)
  have eq := (Submodule.equivMapOfInjective T inj (axis J)).finrank_eq
  have nz : axis J ⊓ (axis J).map T ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at dim
    omega
  obtain ⟨p,⟨h1,g,hg,rfl⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  exact ⟨g,fun e => ne (by rw [e,map_zero]),hg,h1⟩

theorem all_common (low : finrank K J ≤ 3) {g : K[X]} (hg : g ≠ 0)
    (h0 : g ∈ axis J) (h1 : g*X ∈ axis J) : J = common g 2 := by
  symm
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [common_dim hg];exact low)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_common.mp hp
  have hh (j : ℕ) (hj : j ∈ Finset.range 3) : g*X^j ∈ J := by
    have hj' := Finset.mem_range.mp hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simpa using (axis_mem.mp h0).1
    · simpa using (axis_mem.mp h1).1
    · rw [sq,←mul_assoc]; exact (axis_mem.mp h1).2
  rw [q.as_sum_range_C_mul_X_pow' (show q.natDegree < 3 by omega),Finset.mul_sum]
  apply J.sum_mem
  intro i hi
  rw [mul_left_comm, C_mul']
  exact J.smul_mem _ (hh i hi)
end M122Low
#print axioms M122Low.mem_common
#print axioms M122Low.common_dim
#print axioms M122Low.intersection
#print axioms M122Low.all_common

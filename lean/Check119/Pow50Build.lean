import Check119.Pow50Step
noncomputable section
namespace Pow50
open Finset Module Double122
open P50 (Same)
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem construct {d : ℕ} (hd : 1 ≤ d) (dim : finrank ℝ E = d)
    (A : I → E →ₗ[ℝ] ℝ) (k : ℕ) (J : Finset I) (size : J.card ≤ (k+1)*(d-1)) :
    ∃ X Y : Fin (2^k) → E, Function.Injective X ∧ Function.Injective Y ∧
    (∀ i j,X i ≠ Y j) ∧ ∀ i ∈ J, Same (A i ∘ X) (A i ∘ Y) := by
  classical
  induction k generalizing J with
  | zero =>
    simp only [zero_add,one_mul] at size
    obtain ⟨v,hv,h⟩ := singular A J (by omega)
    rw [pow_zero]
    refine ⟨fun _ => v,fun _ => 0,Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _,fun _ _ => hv,fun i hi => ⟨Equiv.refl _,?_⟩⟩
    intro j
    exact (h i hi).trans (map_zero _).symm
  | succ k ih =>
    obtain ⟨B,sub,b⟩ := exists_subset_card_eq (min_le_left J.card (d-1))
    obtain ⟨v,hv,h⟩ := singular A B (by omega)
    have sm : (J \ B).card ≤ (k+1)*(d-1) := by
      rw [card_sdiff_of_subset sub,b]
      rw [Nat.succ_mul] at size
      omega
    obtain ⟨X,Y,x,y,off,hxy⟩ := ih (J \ B) sm
    obtain ⟨t,ht⟩ := along (Sum.elim X Y) v hv
    obtain ⟨u,w,g⟩ := distinct X Y x y off (t • v) ht
    let e : Fin (2^(k+1)) ≃ (Fin (2^k) ⊕ Fin (2^k)) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_two])
    refine ⟨join X Y (t • v) ∘ e,join Y X (t • v) ∘ e,u.comp e.injective,w.comp e.injective,
      fun i j => g (e i) (e j),?_⟩
    intro i hi
    apply reindex e (shift X Y (t • v) (A i) ?_)
    by_cases z : i ∈ B
    · exact Or.inl (by rw [map_smul,h i z,smul_zero])
    · exact Or.inr (hxy i (mem_sdiff.mpr ⟨hi,z⟩))
end Pow50
#print axioms Pow50.construct

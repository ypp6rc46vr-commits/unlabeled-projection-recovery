import Check119.Small51Axis
namespace Small51
open P50 F51 Iso51
theorem close {d : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} {X Y : Side 4 d} {σ : I → Perm 4}
    (c : Low51.Config v X Y σ) (hd : d=4) (ext : Extends (M X Y)) : False := by
  by_cases h : ∃ i,rank X Y (σ i)=1
  · obtain ⟨i,hi⟩ := h
    exact axis c hd ext hi
  push Not at h
  exact plain c hd ext h
end Small51

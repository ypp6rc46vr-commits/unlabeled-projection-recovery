import Check119.Flag50
import Check119.Ent50Match
namespace Flag50
open Module Submodule Set Ent50
noncomputable section
variable {J I : Type} [Fintype J] [Fintype I] {d : ℕ} (T : Set (P50.Vec d))
    (X : J → P50.Vec d) (hX : ∀ j,X j ∈ span ℚ T)
def pack (hX : ∀ j,X j ∈ span ℚ T) : Data (P50.Vec d) where
  f := f X
  fin := f_finite X
  inc := f_mono X
  zero := f_zero X
  sup := f_super X
  good W := ∃ A : Set (P50.Vec d), A ⊆ span ℚ T ∧ span ℝ A = W
  bot := ⟨∅,empty_subset _,span_empty⟩
  cut W := by
    let A := {x | x ∈ span ℚ T ∧ x ∈ W}
    have l : span ℝ A ≤ W := span_le.mpr (fun _ hx => hx.2)
    refine ⟨span ℝ A,l,⟨A,fun _ hx => hx.1,rfl⟩,?_,?_⟩
    · have e : rel X (span ℝ A) = rel X W := by
        refine le_antisymm (rel_mono X l) (Setoid.le_def.mpr ?_)
        intro i j h
        exact subset_span (show X i-X j ∈ A from ⟨sub_mem (hX i) (hX j),h⟩)
      unfold f
      rw [e]
    rintro _ ⟨B,b,rfl⟩ le
    exact span_mono (fun x hx => ⟨b hx,le (subset_span hx)⟩)

include hX in
theorem rank_bound (W : S (P50.Vec d)) (h : (pack T X hX).good W) :
    dim W ≤ dim (span ℝ T) := by
  obtain ⟨A,a,rfl⟩ := h
  apply mono
  exact span_le.mpr (a.trans (span_subset_span ℚ ℝ T))

variable {v : I × Fin d → ℝ} {k C : ℕ}
include hX in
theorem budget (q : P50.Bound v T k) (le : k ≤ C)
    (R : I → Set (P50.Vec d)) (sub : ∀ i,R i ⊆ span ℚ T)
    (z : ∀ i,∀ x ∈ R i,∑ j,x j*v (i,j)=0) :
    Budget (pack T X hX) (fun i => span ℝ (R i)) (d+(C:ℝ)) := by
  rintro _ ⟨A,a,rfl⟩
  unfold slack
  by_cases hz : span ℝ A = ⊥
  · rw [hz];simp_rw [inf_bot_eq];simp [dim]
  have p := finrank_lt_finrank_of_lt (lt_of_le_of_ne bot_le (Ne.symm hz))
  rw [finrank_bot] at p
  have u := q A R a sub p z
  have n := Nat.mul_le_mul_left C (show 1 ≤ finrank ℝ (span ℝ A) from p)
  rw [Nat.mul_one] at n
  apply sub_nonneg.mpr
  simp_rw [inf_comm (span ℝ (R _)) (span ℝ A)]
  unfold dim
  rw [add_mul]
  exact_mod_cast u.le.trans (Nat.add_le_add_left (le.trans n) _)

theorem total [Nonempty J] (U : I → S (P50.Vec d)) (b : ℝ)
    (ok : Budget (pack T X hX) U b) (pair : ∀ i,1 ≤ f X (U i)) (bp : 0 ≤ b) :
    (Fintype.card I : ℝ) ≤ b * f X ⊤ := by
  by_cases e : Nonempty I
  · obtain ⟨i⟩ := e
    have pos : 0 < f X ⊤ := lt_of_lt_of_le zero_lt_one ((pair i).trans (f_mono X le_top))
    obtain ⟨_,_,t,_,_,_,_,_,s,maj⟩ := flag _ _ _ ok pos
    have l (i) : 1 ≤ t i := (pair i).trans (by simpa using maj i _ le_rfl)
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => l i)).trans s
  haveI := not_nonempty_iff.mp e
  simpa using mul_nonneg bp (show 0 ≤ f X ⊤ by simpa [f_zero] using f_mono X (show ⊥ ≤ (⊤ : S (P50.Vec d)) from bot_le))
end
end Flag50

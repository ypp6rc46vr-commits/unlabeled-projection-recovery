import Check119.OADistanceRun
import Check119.OADistanceHistory

open Finset
namespace OADistance119
variable {I U Z Q D : Type} [Fintype I] [DecidableEq I]
  [DecidableEq Q] [DecidableEq D] [AddCommGroup D]
  (code : U → I → Q) (b : I → Q) (mask : Z → I → D)
  {M : I → Type} (label : ∀ i,M i → Q → D)
  [Fintype U] [Fintype Z] [DecidableEq U]
  (S : ∀ i, Finset (M i))

theorem minimum_iff (e : ImageIndex b) (d : D)
    (hd : (part (observe b label) e (Fintype.piFinset S) d).Nonempty) :
    Minimum (observe b label) (cost code b mask label) e (Fintype.piFinset S) d ↔
    ∀ c, (part (observe b label) e (Fintype.piFinset S) c).Nonempty →
      conditionalValue code b mask label (exposeAt b label S e d) ≤
      conditionalValue code b mask label (exposeAt b label S e c) := by
  let A := part (observe b label) e (Fintype.piFinset S)
  let w := cost code b mask label
  have test (c : D) (hc : (A c).Nonempty) :
      conditionalValue code b mask label (exposeAt b label S e d) ≤
        conditionalValue code b mask label (exposeAt b label S e c) ↔
      (∑ x ∈ A d,w x) * (A c).card ≤ (∑ x ∈ A c,w x) * (A d).card := by
    rw [← computed_exposed code b mask label S e d hd,← computed_exposed code b mask label S e c hc]
    have dp : (0:ℚ) < (A d).card := by exact_mod_cast (card_pos.mpr hd : 0 < (A d).card)
    have cp : (0:ℚ) < (A c).card := by exact_mod_cast card_pos.mpr hc
    rw [div_le_div_iff₀ dp cp]
    simp only [A,w,Nat.cast_le,← Nat.cast_mul]
  constructor
  · exact fun h c hc => (test c hc).mpr (h.2 c)
  intro h
  refine ⟨hd,fun c => ?_⟩
  rcases (A c).eq_empty_or_nonempty with h0|hc
  · unfold A at h0
    simp [h0]
  exact (test c hc).mp (h c hc)

end OADistance119
#print axioms OADistance119.minimum_iff

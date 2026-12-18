import Check119.Low51Five
import Check119.Low51Plain
import Check119.Low51Axes
import Check119.Low51Four
namespace Low51
open P50 MeasureTheory
variable {d : ℕ}

theorem uniform (hd : 5 ≤ d) (v : Fin (3*d-2) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) : works v := by
  by_cases hi : 6 ≤ d
  · exact F51.uniform hi v alg
  have h : d=5 := by omega
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := setup v alg (by omega) h.le bad
  obtain ⟨lo,up⟩ := c.middle
  by_cases r : dim X Y=5
  · exact five c r
  by_cases a : ∃ i,rank X Y (σ i)=1
  · obtain ⟨i,e⟩ := a
    rcases (show dim X Y=3 ∨ dim X Y=4 by omega) with k|k
    · exact three c h k e
    exact four_axis c h k e
  push Not at a
  exact plain c h (by omega) a

theorem threshold (hd : 5 ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ, works v} (3*d-2) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, works v} (3*d-2) := by
  have ae : ∀ᵐ v : Fin (3*d-2) × Fin d → ℝ ∂volume,works v :=
    (Q122.ae_independent _).mono (uniform hd)
  refine ⟨⟨ae.exists,?_⟩,⟨ae,?_⟩⟩
  · rintro m ⟨v,hv⟩
    exact le_of_not_gt (fun h => lower (by omega) h v hv)
  intro m hm
  change ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, works v at hm
  obtain ⟨v,hv⟩ := hm.exists
  exact le_of_not_gt (fun h => lower (by omega) h v hv)
end Low51

import Check119.Tri51Axis
import Check119.Tri51Plain
import Check119.Spin51Main
import Check119.Small51Main
namespace Tri51
open P50 MeasureTheory
variable {d : ℕ}

theorem certified (I : Type) [Fintype I] : Contacts I := by
  intro A s b h z ct dist gen many edge
  exact ⟨Spin51.four b h z s ct dist gen (by omega),fun n => Spin51.seven b h z s ct dist gen n edge⟩

theorem uniform (hd : 3 ≤ d) (v : Fin (3*d-2) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) : works v := by
  by_cases hi : 4 ≤ d
  · exact Small51.uniform hi v alg
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := setup v alg (by omega) (by omega) bad
  by_cases a : ∃ i,rank X Y (σ i)=1
  · obtain ⟨i,e⟩ := a
    exact c.axis e
  push Not at a
  have p (i) : rank X Y (σ i)=2 := by
    have := c.small_rank i;have := c.pos (σ i);have := a i;omega
  exact c.plain p (fun S => certified S)

theorem threshold (hd : 3 ≤ d) :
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
end Tri51

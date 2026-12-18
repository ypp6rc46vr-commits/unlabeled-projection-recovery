import Check119.Small51Close
import Check119.Iso51
namespace Small51
open P50 Iso51 MeasureTheory
variable {d : ℕ}

theorem extension {A : F51.Sub} (iso : A ≤ perp A) : Extends A := by
  constructor
  · rintro D t k ⟨E,g,cap⟩ inc dk mk
    obtain ⟨F,_,p,f⟩ := Iso51.single g inc iso dk mk cap
    exact ⟨F,f,p⟩
  rintro D t k ⟨E,g,cap⟩ inc dk mk
  obtain ⟨F,_,p,f⟩ := Iso51.double g inc iso dk mk cap
  exact ⟨F,f,p⟩

theorem uniform (hd : 4 ≤ d) (v : Fin (3*d-2) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) : works v := by
  by_cases hi : 5 ≤ d
  · exact Low51.uniform hi v alg
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := Low51.setup v alg hd (by omega) bad
  exact close c (by omega) (extension (isotropic c (by omega)))

theorem threshold (hd : 4 ≤ d) :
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
end Small51

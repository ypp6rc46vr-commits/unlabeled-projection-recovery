import Check119.F51PlaneLower
import Check119.F51PlaneUpper
namespace F51Plane
open P50 MeasureTheory
variable {m : ℕ}

theorem upper_many (v : Fin m × Fin 2 → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hm : 5 ≤ m) : works v := by
  let f : T → Fin m × Fin 2 := fun z => (Fin.castLE hm z.1,z.2)
  have fi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨l,r⟩ e
    exact Prod.ext (Fin.ext (congrArg (fun z : Fin m × Fin 2 => z.1.val) e)) (congrArg (fun z : Fin m × Fin 2 => z.2) e)
  intro X Y eq
  exact upper (v ∘ f) (alg.comp f fi) X Y fun i => eq (Fin.castLE hm i)

theorem almost_every (m : ℕ) : ∀ᵐ v : Fin m × Fin 2 → ℝ ∂volume, works v ↔ 5 ≤ m := by
  apply (Q122.ae_independent _).mono
  intro v hv
  exact ⟨fun w => le_of_not_gt (fun t => lower v t w),upper_many v hv⟩

theorem five_ae : ∀ᵐ v : Fin 5 × Fin 2 → ℝ ∂volume, works v :=
  (almost_every 5).mono fun _ h => h.mpr le_rfl

theorem threshold :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin 2 → ℝ, works v} 5 ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin 2 → ℝ ∂volume, works v} 5 := by
  refine ⟨⟨five_ae.exists,?_⟩,⟨five_ae,?_⟩⟩
  · rintro n ⟨v,hv⟩
    exact le_of_not_gt fun e => lower v e hv
  intro n w
  change ∀ᵐ v : Fin n × Fin 2 → ℝ ∂volume, works v at w
  obtain ⟨v,t⟩ := w.exists
  exact le_of_not_gt fun e => lower v e t

end F51Plane
#print axioms F51Plane.upper_many
#print axioms F51Plane.almost_every
#print axioms F51Plane.five_ae
#print axioms F51Plane.threshold

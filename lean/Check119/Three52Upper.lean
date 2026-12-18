import Check119.Three52Field
import Check119.TriResult
namespace Three52
open P50 Tri119 Flag50 MeasureTheory
variable {I : Type} [Fintype I] {n m d : ℕ}

theorem ae_iff :
    (∀ᵐ v : I × Fin d → ℝ ∂volume,Recover n v) ↔
    (∀ v : I × Fin d → ℝ,AlgebraicIndependent ℚ v → Recover n v) := by
  constructor
  · intro h v hv
    obtain ⟨w,hw,ok⟩ := ((Q122.ae_independent _).and h).exists
    exact Three52.transfer hv hw ok
  intro h
  exact (Q122.ae_independent _).mono h

theorem subtable {v : I × Fin d → ℝ} (size : m ≤ Fintype.card I)
    (alg : AlgebraicIndependent ℚ v)
    (ae : ∀ᵐ w : Fin m × Fin d → ℝ ∂volume,Recover n w) : Recover n v := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card I by simpa)
  let f := fun p : Fin m × Fin d => (e p.1,p.2)
  have inj : Function.Injective f := fun _ _ h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun z : I × Fin d => z.2) h)
  intro X Y h
  exact ae_iff.mp ae (v ∘ f) (alg.comp f inj) X Y (fun i => h (e i))

theorem three {v : I × Fin d → ℝ} (size : 2*d ≤ Fintype.card I)
    (alg : AlgebraicIndependent ℚ v) : Recover 3 v :=
  subtable size alg (ae_2d d)

omit [Fintype I] in
theorem on_rows {v : I × Fin d → ℝ} (alg : AlgebraicIndependent ℚ v)
    (S : Finset I) (many : 2*d ≤ S.card) (X Y : Fin 3 → Vec d)
    (h : ∀ i ∈ S,Same (fun a => proj v (X a) i) (fun a => proj v (Y a) i)) :
    Same X Y := by
  let f := fun p : ↥S × Fin d => (p.1.val,p.2)
  have inj : Function.Injective f := fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : I × Fin d => z.2) e)
  exact three (by rw [Fintype.card_coe];exact many) (alg.comp f inj) X Y (fun i => h i i.property)
end Three52
#print axioms Three52.ae_iff
#print axioms Three52.subtable
#print axioms Three52.three
#print axioms Three52.on_rows

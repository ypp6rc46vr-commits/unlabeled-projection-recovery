import Check119.Three52Upper
import Check119.Three52Double
namespace Three52
open P50 Flag50 Finset MeasureTheory
variable {I : Type} [Fintype I] {m d n : ℕ}

theorem obstruction {v : I × Fin d → ℝ} (h : Amb (Pow50.row v) univ n) :
    ¬ Recover n v := by
  obtain ⟨X,Y,ne,p⟩ := h
  exact fun ok => ne (ok X Y (fun i => p i (mem_univ i)))

theorem lower_three (hd : 2 ≤ d) (hm : Fintype.card I < 2*d) (v : I × Fin d → ℝ) :
    ¬ Recover 3 v := obstruction (triples _ hd (by rwa [card_univ]))

theorem lower_six (hd : 2 ≤ d) (hm : Fintype.card I < 3*d-1) (v : I × Fin d → ℝ) :
    ¬ Recover 6 v := obstruction (six_rows _ hd (by rwa [card_univ]))

theorem six (hd : 2 ≤ d) (hm : m < 3*d-1) (v : Fin m × Fin d → ℝ) :
    ¬ Recover 6 v := lower_six hd (by rwa [Fintype.card_fin]) v

theorem seven (hd : 2 ≤ d) (hm : m < 3*d-1) (v : Fin m × Fin d → ℝ) :
    ¬ Recover 7 v := fun ok => six hd hm v (Pow50.step ok)

theorem exact_three (d : ℕ) (hd : 2 ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ,Recover 3 v} (2*d) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume,Recover 3 v} (2*d) := by
  have lo (m : ℕ) (v : Fin m × Fin d → ℝ) (h : Recover 3 v) : 2*d ≤ m :=
    le_of_not_gt (fun a => lower_three hd (by rwa [Fintype.card_fin]) v h)
  have hi : ∀ᵐ v : Fin (2*d) × Fin d → ℝ ∂volume,Recover 3 v := Tri119.ae_2d d
  refine ⟨⟨hi.exists,?_⟩,⟨hi,?_⟩⟩
  · rintro m ⟨v,h⟩
    exact lo m v h
  intro m h
  obtain ⟨v,hv⟩ := (show ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover 3 v from h).exists
  exact lo m v hv
end Three52
#print axioms Three52.lower_three
#print axioms Three52.lower_six
#print axioms Three52.six
#print axioms Three52.seven
#print axioms Three52.exact_three

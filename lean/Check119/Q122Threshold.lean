import Check119.Q122Switch
namespace Q122
open Cube122 Equiv Tri119 Module Finset MeasureTheory
noncomputable section
variable {d m : ℕ}

def Works (v : Fin m × Fin d → ℝ) := ∀ X Y : S → Space d,
    (∀ i, ∃ σ : Equiv.Perm S, ∀ a, proj v (X a) i = proj v (Y (σ a)) i) →
    ∃ σ : Equiv.Perm S, ∀ a,X a=Y (σ a)

theorem lower (hd : 2 ≤ d) (hm : m < 3*d-2) (v : Fin m × Fin d → ℝ) : ¬ Works v := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin 3 × Fin (d-1)) by simp;omega)
  let a (i : Fin m) := fun j => v (i,j)
  let f : Fin 3 × Fin (d-1) → Space d := Function.extend e a 0
  let A (g : Fin 3) := LinearMap.pi (fun j : Fin (d-1) => pairing d (f (g,j)))
  have b (i) : ∃ u : Space d, u ≠ 0 ∧ ∀ j,pairing d (f (i,j)) u = 0 := by
    by_contra! h
    have q : Function.Injective (A i) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      by_contra n
      obtain ⟨j,ne⟩ := h x n
      exact ne (congrFun hx j)
    have l := LinearMap.finrank_le_finrank_of_injective q
    simp only [Space,Module.finrank_pi,Fintype.card_fin] at l
    omega
  choose u hu z using b
  intro h
  apply parity _ _ _ (hu 0) (hu 1) (hu 2)
  apply h
  intro i
  have w : pairing d (a i) (u (e i).1) = 0 := by
    have t := z (e i).1 (e i).2
    simpa only [Prod.mk.eta,f,e.injective.extend_apply] using t
  apply matched _ _ _ (pairing d (a i))
  generalize (e i).1 = k at w
  fin_cases k
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr w)

theorem threshold (d : ℕ) (hd : 2 ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ, Works v} (3*d-2) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Works v} (3*d-2) := by
  refine ⟨⟨four_exists d hd,?_⟩,⟨four_ae d hd,?_⟩⟩
  · rintro m ⟨v,hv⟩
    exact le_of_not_gt (fun h => lower hd h v hv)
  · intro m hm
    change ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Works v at hm
    obtain ⟨v,hv⟩ := hm.exists
    exact le_of_not_gt (fun h => lower hd h v hv)
end
end Q122
#print axioms Q122.lower
#print axioms Q122.threshold

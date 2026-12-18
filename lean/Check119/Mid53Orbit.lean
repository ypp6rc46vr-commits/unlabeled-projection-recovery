import Check119.Seven53Base
set_option maxHeartbeats 1000000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem fiber_three (f : Fin 7 → ℝ) (x y : Fin 7) (n : f x ≠ f y) :
    ∃ i,(univ.filter fun j => f j=f i).card ≤ 3 := by
  by_contra! big
  have p := big x
  have q := big y
  have dj : Disjoint (univ.filter fun j => f j=f x) (univ.filter fun j => f j=f y) :=
    disjoint_left.mpr (fun i a b => n ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  have t := card_le_univ ((univ.filter fun j => f j=f x) ∪ (univ.filter fun j => f j=f y))
  rw [card_union_of_disjoint dj,Fintype.card_fin] at t
  omega

theorem travel (B : Finset (Fin 7)) (b : B.card ≤ 3) (f : Perm 6)
    (step : ∀ i ∈ B,f i ∈ B) (moves : ∀ i ∈ B,f i ≠ i) (i k : Fin 7) (hi : i ∈ B) (hk : k ∈ B) :
    i=k ∨ f i=k ∨ f (f i)=k := by
  by_contra! no
  obtain ⟨x,y,z⟩ := no
  have l := step i hi
  have m := step k hk
  have only (j) (hj : j ∈ B) : j=i ∨ j=f i ∨ j=k := by
    by_contra! r
    have sub : ({j,i,f i,k} : Finset _) ⊆ B := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> assumption
    have c := (card_le_card sub).trans b
    simp [r,x,y,(moves i hi).symm] at c
  have u : f (f i)=i := ((only _ (step _ l)).resolve_right
    (not_or_intro (moves _ l) z))
  rcases only _ m with a|a|a
  · exact y (f.injective (u.trans a.symm))
  · exact x (f.injective a.symm)
  exact moves _ hk a
end
end Seven53

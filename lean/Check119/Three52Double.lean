import Check119.Three52Triples
namespace Three52
open P50 (Same Vec)
open Finset Double122
variable {I K : Type} {n d : ℕ} [Fintype K] {A : I → Vec d →ₗ[ℝ] ℝ} {J : Finset I}

theorem triples (A : I → Vec d →ₗ[ℝ] ℝ) (hd : 2 ≤ d)
    (m : J.card < 2*d) : Amb A J 3 := by
  classical
  by_cases small : J.card < d
  · obtain ⟨u,nu,hu⟩ := block A J small
    exact pair u u nu nu (fun i hi => Or.inl (hu i hi))
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < J.card by omega)
  have s := card_erase_of_mem hl
  obtain ⟨B,sub,b⟩ := exists_subset_card_eq (show d-1 ≤ (J.erase l).card by omega)
  apply triple_blocks A hd B ((J.erase l) \ B) (by omega)
    (by rw [card_sdiff_of_subset sub];omega) l
  intro i hi
  by_cases t : i ∈ B
  · exact Or.inl t
  by_cases w : i = l
  · exact Or.inr (Or.inr w)
  exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_erase.mpr ⟨w,hi⟩,t⟩))

theorem separate_blocks (X Y : K → Vec d) (z : Vec d) (ne : ¬ Same X Y)
    (gap : ∀ i j, X i ≠ X j + z) : ¬ Same (join X Y z) (join Y X z) := by
  rintro ⟨p,hp⟩
  have step (i : K) : ∃ j,p (.inl i) = .inl j := by
    cases e : p (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      have h := hp (.inl i)
      rw [e] at h
      exact (gap i j h).elim
  choose f h using step
  have inj : Function.Injective f := by
    intro i j w
    exact Sum.inl.inj (p.injective ((h i).trans ((congrArg Sum.inl w).trans (h j).symm)))
  apply ne
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i => ?_⟩
  have e := hp (.inl i)
  rw [h] at e
  exact e

theorem multiply {B : Finset I} (kernel : B.card < d)
    (C : Finset I) (cover : ∀ i ∈ J,i ∈ B ∨ i ∈ C) (fail : Amb A C n) : Amb A J (2*n) := by
  obtain ⟨u,nu,k⟩ := block A B kernel
  obtain ⟨X,Y,ne,p⟩ := fail
  obtain ⟨t,ht⟩ := Pow50.along X u nu
  let e : Fin (2*n) ≃ (Fin n ⊕ Fin n) := Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨join X Y (t • u) ∘ e,join Y X (t • u) ∘ e,?_,?_⟩
  · intro q
    apply separate_blocks X Y (t • u) ne ht
    simpa [Function.comp_assoc] using Pow50.reindex e.symm q
  intro i hi
  apply Pow50.reindex e (Pow50.shift X Y (t • u) (A i) ?_)
  rcases cover i hi with b|c
  · exact Or.inl (by rw [map_smul,k i b,smul_zero])
  exact Or.inr (p i c)

theorem six_rows (A : I → Vec d →ₗ[ℝ] ℝ) (hd : 2 ≤ d)
    (m : J.card < 3*d-1) : Amb A J 6 := by
  classical
  obtain ⟨B,sub,b⟩ := exists_subset_card_eq (min_le_left J.card (d-1))
  have c : (J \ B).card < 2*d := by rw [card_sdiff_of_subset sub];omega
  apply multiply (B:=B) (n:=3) (by omega) (J \ B) _ (triples A hd c)
  intro i hi
  by_cases t : i ∈ B
  · exact Or.inl t
  exact Or.inr (mem_sdiff.mpr ⟨hi,t⟩)
end Three52
#print axioms Three52.triples
#print axioms Three52.separate_blocks
#print axioms Three52.multiply
#print axioms Three52.six_rows

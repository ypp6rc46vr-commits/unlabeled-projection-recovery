import Check119.F51Cube
namespace F51Cube
open P50 Finset
noncomputable section
variable {n : ℕ} {X Y : Cloud n} {A B : Cloud 5} {c : Coord}

theorem Grid.move (g : Grid X Y) (off : ∀ i j,X i≠Y j) (c : Coord) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, X i c ≠ Y (p i) c) ∧
      ∀ i k,k≠c → X i k=Y (p i) k := by
  obtain ⟨p,h⟩ := g c
  refine ⟨p,fun i eq => off i (p i) (funext fun k => ?_),h⟩
  by_cases e : k=c
  · rw [e,eq]
  exact h i k e

theorem Grid.two_vals (g : Grid X Y) (off : ∀ i j,X i≠Y j)
    (lo : 0 < n) (up : n ≤ 5) (c : Coord) : (vals X c).card = 2 := by
  obtain ⟨p,h,_⟩ := g.move off c
  let i : Fin n := ⟨0,lo⟩
  have a := g.no_single off c
  have b : 1 < (vals X c).card := one_lt_card_iff_nontrivial.mpr
    ⟨_,mem_image_of_mem _ (mem_univ i),_,g.in_vals c (p i),h i⟩
  omega

theorem Grid.even (g : Grid X Y) (off : ∀ i j,X i≠Y j) (up : n≤5) :
    ∃ r : ℕ,n = r+r := by
  by_cases hn : 0 < n
  · let i : Fin n := ⟨0,hn⟩
    let P := fun j => X j 0 = X i 0
    obtain ⟨p,m,_⟩ := g.move off 0
    obtain ⟨a,_,e,_⟩ := others 0
    obtain ⟨q,v⟩ := g a
    let z := p.trans q.symm
    have ne (j) : X j 0 ≠ X (z j) 0 := by
      rw [v (z j) 0 e.symm,show q (z j)=p j from q.apply_symm_apply _]
      exact m j
    have flip (j) : ¬P (z j) ↔ P j := by
      have mem (k) : X k 0 ∈ vals X 0 := mem_image_of_mem _ (mem_univ k)
      constructor
      · intro t
        exact other (g.two_vals off hn up 0).le (mem (z j)) (mem j) (mem i) (ne j) (Ne.symm t)
      exact fun b r => ne j (b.trans r.symm)
    have part : (univ.filter P).card = (univ.filter fun j => ¬P j).card := by
      apply card_bij (fun j _ => z j)
      · exact fun j hj => mem_filter.mpr ⟨mem_univ _,(flip j).mpr (mem_filter.mp hj).2⟩
      · exact fun _ _ _ _ r => z.injective r
      intro k hk
      obtain ⟨j,rfl⟩ := z.surjective k
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(flip j).mp (mem_filter.mp hk).2⟩,rfl⟩
    have s := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin n))) P
    rw [card_univ,Fintype.card_fin,←part] at s
    exact ⟨_,s.symm⟩
  exact ⟨0,by omega⟩

theorem Grid.five (g : Grid A B) (bad : ¬Same A B) :
    ∃ i j, A i=B j ∧ Grid (tail i A) (tail j B) ∧ ∀ x y, tail i A x ≠ tail j B y := by
  by_cases e : ∃ i j, A i=B j
  · obtain ⟨i,j,h⟩ := e
    exact ⟨i,j,h,g.cancel h,(g.cancel h).four (fun q => bad ((P50.cancel i j h).mpr q))⟩
  push Not at e
  obtain ⟨r,z⟩ := g.even e le_rfl
  omega

end
end F51Cube
#print axioms F51Cube.Grid.move
#print axioms F51Cube.Grid.two_vals
#print axioms F51Cube.Grid.even
#print axioms F51Cube.Grid.five

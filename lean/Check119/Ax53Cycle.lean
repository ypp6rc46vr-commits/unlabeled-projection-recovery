import Check119.Ax53Fee
set_option maxHeartbeats 1500000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem threeBlock (gh : ∀ i,g i≠h i) (gj : ∀ i,g i≠j i) (hj : ∀ i,h i≠j i)
    (p : count (L g ⊓ L h ⊓ L j)=2) :
    let f : Perm 6 := g.trans h.symm
    ∃ B : Finset (Fin 7),B.card=3 ∧ (∀ i ∈ B,f i ∈ B) ∧ (∀ i ∈ B,j i=g (f i)) := by
  intro f
  have u : count (L g ⊔ L h ⊔ L j)+2=14 := p ▸ (show count (L g ⊔ L h ⊔ L j)+count (L g ⊓ L h ⊓ L j)=14 from HeptTri52.orth _ _ _)
  obtain ⟨B,⟨i,hi⟩,b,s,t,_⟩ := simultaneous (l:=j) (g:=g) (h:=h) (j:=j) (by omega) le_sup_right
  have mv (x) (_ : x ∈ B) : f x≠x := fun e => gh x (h.symm_apply_eq.mp e)
  have non (x) : x≠h.symm (j x) := fun e => hj x (h.eq_symm_apply.mp e)
  have ne (x) : f x ≠ h.symm (j x) := fun e => gj x (h.symm.injective e)
  refine ⟨B,le_antisymm b ?_,s,?_⟩
  · have sub : ({i,f i,h.symm (j i)} : Finset _) ⊆ B := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hi
      · exact s _ hi
      exact t _ hi
    simpa [(mv i hi).symm,non i,ne i] using card_le_card sub
  intro k hk
  have e := ((travel B b f s mv k _ hk (t _ hk)).resolve_left (non k)).resolve_left (ne k)
  exact (h.symm.injective e).symm

theorem blockUnique (f : Perm 6) (move : ∀ i,f i≠i) (B C : Finset (Fin 7))
    (b : B.card=3) (c : C.card=3) (s : ∀ i ∈ B,f i ∈ B) (t : ∀ i ∈ C,f i ∈ C) : B=C := by
  obtain ⟨x,hx⟩ : (B ∩ C).Nonempty := by
    by_contra none
    let D := B ∪ C
    have u : D.card=6 := by
      have w := card_union_add_card_inter B C
      have : (B ∩ C).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp none)
      unfold D;omega
    have sub : D.image f ⊆ D := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (mem_union.mp hi).elim (fun z => mem_union_left _ (s i z)) (fun z => mem_union_right _ (t i z))
    have eq := eq_of_subset_of_card_le sub (card_image_of_injective D f.injective).ge
    obtain ⟨y,hy⟩ := card_eq_one.mp (show Dᶜ.card=1 by rw [card_compl,u];rfl)
    have m : y ∈ Dᶜ := by simp [hy]
    have n : f y ∈ Dᶜ := by
      apply mem_compl.mpr
      intro a
      obtain ⟨k,hk,e⟩ := mem_image.mp (eq.ge a)
      exact mem_compl.mp m (f.injective e ▸ hk)
    exact move y (mem_singleton.mp (hy ▸ n))
  obtain ⟨a,z⟩ := mem_inter.mp hx
  apply eq_of_subset_of_card_le _ (by omega)
  intro i hi
  rcases travel B b.le f s (fun i _ => move i) x i a hi with rfl|rfl|rfl
  · exact z
  · exact t _ z
  exact t _ (t _ z)

theorem repeatEdge (gh : ∀ i,g i≠h i) (gj : ∀ i,g i≠j i) (hj : ∀ i,h i≠j i)
    (p : count (L g ⊓ L h ⊓ L j)=2) :
    ∃ i,∀ l : Perm 6,(∀ i,g i≠l i) → (∀ i,h i≠l i) →
      count (L g ⊓ L h ⊓ L l)=2 → l i=j i := by
  obtain ⟨B,b,s,t⟩ := threeBlock gh gj hj p
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<B.card by omega)
  refine ⟨i,?_⟩
  intro l gl hl u
  obtain ⟨C,c,y,w⟩ := threeBlock gh gl hl u
  have e := blockUnique (g.trans h.symm) (fun i e => gh i (h.symm_apply_eq.mp e)) B C b c s y
  exact (w i (e ▸ hi)).trans (t i hi).symm
end
end Seven53

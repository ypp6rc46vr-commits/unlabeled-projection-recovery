import Check119.Axis51Vector
set_option maxHeartbeats 750000
namespace Axis51
noncomputable section
open P50 Finset Module
variable {A B C : Block} {I : Type} [Fintype I]

open P50Perm
variable {g h : P50.Perm 4}

theorem invSize (p : P50.Perm 4) (n : ∀ i,p i ≠ i)
    (inv : ∀ i, p i ∈ A ↔ i ∈ A) (ne : A.Nonempty) : 2 ≤ A.card := by
  obtain ⟨i,hi⟩ := ne
  have sub : ({p i,i} : Block) ⊆ A := by
    exact insert_subset_iff.mpr ⟨(inv i).mpr hi,singleton_subset_iff.mpr hi⟩
  have size := card_le_card sub
  simpa [n i] using size

theorem pairExists (p : P50.Perm 4) (n : ∀ i,p i ≠ i) (dim : Fintype.card (Idx p)=2) :
    ∃ A : Block, A.card=2 ∧ ∀ i,p i ∈ A ↔ i ∈ A := by
  classical
  obtain ⟨x,y,ne⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card (Idx p) by omega)
  obtain ⟨i,hi⟩ := idx_surj p x
  obtain ⟨j,hj⟩ := idx_surj p y
  let B : Block := univ.filter (fun k => idx p k=x)
  have key (k) : k ∈ B ↔ idx p k=x := by simp [B]
  have u (k) : p k ∈ B ↔ k ∈ B := by rw [key,key,idx_apply]
  have v (k) : p k ∈ Bᶜ ↔ k ∈ Bᶜ := by rw [mem_compl,mem_compl,u]
  have s := invSize p n u ⟨i,(key _).mpr hi⟩
  have t := invSize p n v ⟨j,mem_compl.mpr (by rw [key,hj];exact ne.symm)⟩
  have q : B.card+Bᶜ.card=5 := card_add_card_compl B
  by_cases b : B.card=2
  · exact ⟨B,b,u⟩
  exact ⟨Bᶜ,by omega,v⟩

theorem jointFlag (dis : ∀ i,g i ≠ h i) (dim : F51.count (L g ⊓ L h)=2) :
    ∃ A : Block, A.card=2 ∧ emb g (flag A) ∈ (L g ⊓ L h : F51.Sub) := by
  have n (i) : (g⁻¹*h) i ≠ i := fun e => dis i (Equiv.Perm.inv_eq_iff_eq.mp e).symm
  have k : Fintype.card (Idx (g⁻¹*h))=2 := by
    rw [idx_card,← dim_joint]
    exact dim
  obtain ⟨A,a,p⟩ := pairExists _ n k
  refine ⟨A,a,⟨_,rfl⟩,(graph h _).mpr fun i => ?_⟩
  change flag A i = flag A ((g⁻¹*h) i)
  simp only [flag,p]

theorem forces (dis : ∀ i, g i ≠ h i)
    (e : emb g (flag A) ∈ L h) {x y : Pt} (a : A={x,y}) : h x = g y := by
  subst A
  have k := (graph h _).mp e x
  change flag _ x = flag _ (g.symm (h x)) at k
  have m : g.symm (h x) ∈ ({x,y} : Block) := by
    by_contra n
    simp [flag,n] at k
  rcases mem_insert.mp m with u|u
  · exact (dis x (g.symm_apply_eq.mp u).symm).elim
  exact g.symm_apply_eq.mp (mem_singleton.mp u)

end
end Axis51
#print axioms Axis51.invSize
#print axioms Axis51.pairExists
#print axioms Axis51.jointFlag
#print axioms Axis51.forces

import Check119.Hept52Triad
import Check119.HeptFlat52
set_option maxHeartbeats 1200000
namespace Hept52.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h : Perm 6}

theorem frame (c : Case v X Y σ) (r : dim X Y=7)
    (S : Finset I) (large : d-1<S.card) (p : ∀ i ∈ S,rank X Y (σ i)=2) :
    ∃ (J : Sub) (u : Fin 3 → Dom) (f : Fin 3 → Perm 6),count J=3 ∧
      J ⊔ span ℝ (Set.range u)=K X Y ∧ (∀ i,J ≤ L (f i)) ∧ (∀ i j,j≠i → u j ∈ L (f i)) := by
  let D (i : I) := dual X Y (σ i)
  have dh (i) : D i ≤ K X Y := inf_le_left
  have dl (i) : D i ≤ L (σ i) := inf_le_right
  have s (i) (hi : i ∈ S) : count (D i)=5 := by
    have : rank X Y (σ i)+count (D i)=7 := count_dual _ _ _
    have := p i hi;omega
  have size : count (K X Y)=6 := by
    have : dim X Y + count (K X Y)=13 := dimK X Y c.cx
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj,ij⟩ : ∃ j ∈ S,D i≠D j := by
    by_contra! all
    exact large.not_ge (HeptFlat52.shared σ c.edge (D i) (show 4 ≤ count (D i) by rw [s i hi];decide)
      S fun j hj => (all j hj).le.trans (dl j))
  have e := three_of_ne (dh i) (dh j) (s i hi) (s j hj) size ij
  obtain ⟨k,hk,out⟩ : ∃ k ∈ S,¬D i ⊓ D j ≤ D k := by
    by_contra! all
    exact large.not_ge (HeptFlat52.shared σ c.edge _ e.ge S fun k hk => (all k hk).trans (dl k))
  obtain ⟨J,u,dj,sp,ja,jb,jc,x,y,z⟩ := independent (dh i) (dh j) (dh k)
    (s i hi) (s j hj) (s k hk) size ij out
  refine ⟨J,u,![σ i,σ j,σ k],dj,sp,?_,?_⟩
  · intro l
    fin_cases l
    · exact ja.trans (dl i)
    · exact jb.trans (dl j)
    exact jc.trans (dl k)
  intro l q n
  fin_cases l
  · exact dl i (x q n)
  · exact dl j (y q n)
  exact dl k (z q n)

theorem short (c : Case v X Y σ) (J : Sub) (g : Perm 6) (jg : J ≤ L g)
    (i : Fin 7) (few : ∀ j : Fin 7,(∀ x ∈ J,x.1 j=x.1 i) → j=i)
    (S : Finset I) (all : ∀ l ∈ S,J ≤ L (σ l)) : S.card ≤ d-1 := by
  apply le_trans _ (c.edge i (g i))
  apply card_le_card
  intro l hl
  refine mem_filter.mpr ⟨mem_univ _,g.symm_apply_eq.mp (few (g.symm (σ l i)) ?_)⟩
  intro x hx
  rw [(graph _ _).mp (jg hx),Equiv.apply_symm_apply,(graph _ _).mp (all l hl hx) i]

theorem eight (c : Case v X Y σ) (r : dim X Y=8) (S : Finset I)
    (p : ∀ i ∈ S,rank X Y (σ i)=2) : S.card ≤ d-1 := by
  have size : count (K X Y)=5 := by
    have : dim X Y + count (K X Y)=13 := dimK X Y c.cx
    omega
  apply HeptFlat52.shared σ c.edge (K X Y) (show 4 ≤ count (K X Y) by omega)
  intro i hi
  have t : count (dual X Y (σ i))=5 := by have := count_dual X Y (σ i);have := p i hi;omega
  exact inf_eq_left.mp (eq_of_le_of_finrank_eq inf_le_left (t.trans size.symm))
end Hept52.Case

import Check119.Hex52Triad
import Check119.HexFlat52
set_option maxHeartbeats 1200000
namespace Hex52.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}
  {g h : Perm 5}

theorem plentiful (c : Case v X Y σ) (r : dim X Y=6)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) (ex : ∃ i,rank X Y (σ i)=2) :
    2*(d-1)<(univ.filter fun i => rank X Y (σ i)=2).card := by
  have hd := c.hd
  have m := c.m
  let S := univ.filter fun i => rank X Y (σ i)=2
  have k (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have l : 3*Fintype.card I ≤ (∑ i,rank X Y (σ i))+S.card := Q122.cost_lb _ 2 pos
  obtain ⟨i,hi⟩ := ex
  have ne : S.Nonempty := ⟨i,by simp [S,hi]⟩
  have w := c.cap (σ i)
  rw [r,hi,show price 5 5 6 2=12 by decide] at w
  obtain ⟨a,ha,b,hb,e⟩ := far c.edge S 4 (by omega) ne
  unfold meet at e
  have x : count (dual X Y (σ a))=4 := by have := count_dual X Y (σ a);have := k a ha;omega
  have y : count (dual X Y (σ b))=4 := by have := count_dual X Y (σ b);have := k b hb;omega
  obtain ⟨_,u,_,_,z,t⟩ := two_bound c (σ a) (σ b)
  rw [r,x,y] at t
  have j : 3 ≤ count (dual X Y (σ a) ⊓ dual X Y (σ b)) := by omega
  have j' := u.trans e
  change 2*(d-1)<S.card
  interval_cases count (dual X Y (σ a) ⊓ dual X Y (σ b)) <;> unfold fee cost at t <;> omega

theorem frame (c : Case v X Y σ) (r : dim X Y=6)
    (S : Finset I) (large : 2*(d-1)<S.card) (p : ∀ i ∈ S,rank X Y (σ i)=2) :
    ∃ (J : Sub) (u : Fin 3 → Dom) (f : Fin 3 → Perm 5),count J=2 ∧
      J ⊔ span ℝ (Set.range u)=K X Y ∧ (∀ i,J ≤ L (f i)) ∧ (∀ i j,j≠i → u j ∈ L (f i)) := by
  let D (i : I) := dual X Y (σ i)
  have dh (i) : D i ≤ K X Y := inf_le_left
  have dl (i) : D i ≤ L (σ i) := inf_le_right
  have s (i) (hi : i ∈ S) : count (D i)=4 := by
    have : rank X Y (σ i)+count (D i)=6 := count_dual _ _ _
    have := p i hi;omega
  have size : count (K X Y)=5 := by
    have : dim X Y + count (K X Y)=11 := dimK X Y c.cx
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj,ij⟩ : ∃ j ∈ S,D i≠D j := by
    by_contra! all
    exact large.not_ge (HexFlat52.shared σ c.edge (D i) (show 3 ≤ count (D i) by rw [s i hi];decide)
      S fun j hj => (all j hj).le.trans (dl j))
  have e := three_of_ne (dh i) (dh j) (s i hi) (s j hj) size ij
  obtain ⟨k,hk,out⟩ : ∃ k ∈ S,¬D i ⊓ D j ≤ D k := by
    by_contra! all
    exact large.not_ge (HexFlat52.shared σ c.edge _ e.ge S fun k hk => (all k hk).trans (dl k))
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

theorem short (c : Case v X Y σ) (J : Sub) (g : Perm 5) (jg : J ≤ L g)
    (i : Fin 6) (few : (univ.filter fun j : Fin 6 => ∀ x ∈ J,x.1 j=x.1 i).card ≤ 2)
    (S : Finset I) (all : ∀ l ∈ S,J ≤ L (σ l)) : S.card ≤ 2*(d-1) := by
  let U := univ.filter fun j : Fin 6 => ∀ x ∈ J,x.1 j=x.1 i
  apply HexFlat52.cap σ c.edge S i (U.image g) (card_image_le.trans few)
  intro l hl
  refine mem_image.mpr ⟨g.symm (σ l i),mem_filter.mpr ⟨mem_univ _,?_⟩,g.apply_symm_apply _⟩
  intro x hx
  rw [(graph _ _).mp (jg hx),Equiv.apply_symm_apply,(graph _ _).mp (all l hl hx) i]
end Hex52.Case

import Check119.Seven53Eight
import Check119.HeptFlat52Inside
import Check119.Seven53Setup
import Check119.Hept52Triad
import Check119.HeptFlat52
set_option maxHeartbeats 1200000
namespace Seven53.Case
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
  have e := Hept52.three_of_ne (dh i) (dh j) (s i hi) (s j hj) size ij
  obtain ⟨k,hk,out⟩ : ∃ k ∈ S,¬D i ⊓ D j ≤ D k := by
    by_contra! all
    exact large.not_ge (HeptFlat52.shared σ c.edge _ e.ge S fun k hk => (all k hk).trans (dl k))
  obtain ⟨J,u,dj,sp,ja,jb,jc,x,y,z⟩ := Hept52.independent (dh i) (dh j) (dh k)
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


theorem excludeSeven (c : Case v X Y σ) (r : dim X Y=7) (a : rank X Y g=2)
    (pos : ∀ h,2 ≤ rank X Y h) : False := by
  let S := univ.filter fun i => rank X Y (σ i)=2
  have k (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have t := c.cap g
  rw [r,a] at t
  norm_num [price] at t
  have sum : 3 * Fintype.card I ≤ (∑ i,rank X Y (σ i))+S.card := Q122.cost_lb _ 2 (fun i => pos _)
  have hd := c.hd
  have m := c.m
  have big : d-1<S.card := by omega
  obtain ⟨J,u,f,dj,sp,jf,axes⟩ := c.frame r S big k
  have no (p) : rank X Y p ≠ 1 := by have := pos p;omega
  obtain ⟨i,few⟩ := HeptFlat52.small c.cx r no J u f sp jf axes dj
  exact big.not_ge (c.short J (f 0) (jf 0) i few S (fun l hl =>
    HeptFlat52.inside c.cx r no J u f sp jf axes (σ l) (k l hl)))

theorem excludeNine (c : Case v X Y σ) (r : dim X Y=9) (a : rank X Y g=3)
    (pos : ∀ i,3 ≤ rank X Y (σ i)) : False := by
  have k : count (K X Y)=4 := by
    have : dim X Y + count (K X Y)=13 := dimK X Y c.cx
    omega
  have lim : (univ.filter fun i => rank X Y (σ i)=3).card ≤ d-1 := by
    apply HeptFlat52.shared σ c.edge (K X Y) k.ge
    intro l hl
    have := (mem_filter.mp hl).2
    exact c.full_dual (by omega)
  have t := c.cap g
  rw [r,a] at t
  norm_num [price] at t
  have sum := Q122.cost_lb _ 3 pos
  have hd := c.hd
  have m := c.m
  omega
end Seven53.Case

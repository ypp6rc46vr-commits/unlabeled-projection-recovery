import Check119.Hex52Far
import Check119.Hex52High
import Check119.HexTri52
set_option maxHeartbeats 1100000
namespace Hex52.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}
  {g h : Perm 5}

theorem no_axis (c : Case v X Y σ) (r : 3 ≤ dim X Y) (hi : dim X Y ≤ 6)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) :
    5 ≤ dim X Y ∧ ∃ i,rank X Y (σ i)=2 := by
  have hd := c.hd
  have m := c.m
  let p i := rank X Y (σ i)
  by_cases ex : ∃ i,p i=2
  · refine ⟨?_,ex⟩
    obtain ⟨i,a⟩ := ex
    have u := c.cap (σ i)
    change ∑ i,p i < d * dim X Y + price 5 5 (dim X Y) (p i) at u
    have := Q122.total_lb p 2 pos
    by_contra! lo
    interval_cases dim X Y <;> rw [a] at u <;> norm_num [price] at u <;> omega
  push Not at ex
  have lo (i) : 3 ≤ p i := by have := ex i;have t : 2 ≤ p i := pos i;omega
  have := Q122.total_lb p 3 lo
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have u := c.cap (σ i)
  have z : p i ≤ 5 := (bounds X Y (σ i) c.cx c.cy).2
  have t := lo i
  change ∑ i,p i < d * dim X Y + price 5 5 (dim X Y) (p i) at u
  interval_cases dim X Y <;> interval_cases p i <;> norm_num [price] at u <;> omega

theorem max_pair (c : Case v X Y σ) (r : dim X Y=5)
    (a : rank X Y g=2) (b : rank X Y h=2) (e : meet g h ≤ 4) :
    (∑ i,rank X Y (σ i)) < d*5+11 ∧
    (meet g h ≤ 2 → (∑ i,rank X Y (σ i)) < d*5+8) := by
  have x : count (dual X Y g)=4 := by have := count_dual X Y g;omega
  have y : count (dual X Y h)=4 := by have := count_dual X Y h;omega
  obtain ⟨_,u,_,_,z,t⟩ := two_bound c g h
  rw [r,x,y] at t
  have j : 2 ≤ count (dual X Y g ⊓ dual X Y h) := by omega
  unfold meet at *
  have j' := u.trans e
  interval_cases count (dual X Y g ⊓ dual X Y h) <;> unfold fee cost at t <;> constructor
    <;> omega

theorem five (c : Case v X Y σ) (r : dim X Y=5)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) (ex : ∃ i,rank X Y (σ i)=2) : False := by
  have hd := c.hd
  have m := c.m
  let S := univ.filter fun i => rank X Y (σ i)=2
  have k (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have l : 3*Fintype.card I ≤ (∑ i,rank X Y (σ i))+S.card := Q122.cost_lb _ 2 pos
  obtain ⟨i,hi⟩ := ex
  have ne : S.Nonempty := ⟨i,by simp [S,hi]⟩
  have w := c.cap (σ i)
  rw [r,hi,show price 5 5 5 2=16 by decide] at w
  obtain ⟨a,ha,b,hb,t⟩ := far c.edge S 4 (by omega) ne
  have first := (c.max_pair r (k a ha) (k b hb) t).1
  obtain ⟨x,hx,y,hy,f⟩ := far c.edge S 3 (by omega) ne
  have cost : (∑ i,rank X Y (σ i)) < d*5+8 := by
    by_cases u : meet (σ x) (σ y) ≤ 2
    · exact (c.max_pair r (k x hx) (k y hy) (by omega)).2 u
    obtain ⟨z,hz,xz,yz⟩ : ∃ z ∈ S,σ x≠σ z ∧ σ y≠σ z := by
      by_contra! none
      let A := fun j => univ.filter fun i => σ i 0=σ j 0
      have t : S ⊆ A x ∪ A y := by
        intro i hi
        by_cases e : σ x=σ i
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rw [e]⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [none i hi e]⟩)
      have := (card_le_card t).trans ((card_union_le _ _).trans (Nat.add_le_add
        (c.edge 0 (σ x 0)) (c.edge 0 (σ y 0))))
      omega
    obtain ⟨E,G,T⟩ := HexTri52.actual c.cx c.cy r (σ x) (σ y) (σ z) xz yz
      (show meet (σ x) (σ y)=3 by omega) (k x hx) (k y hy) (k z hz)
    simpa only [r] using transfer (t:=8) c G T
  have := Q122.total_lb _ 2 pos
  omega
end Hex52.Case

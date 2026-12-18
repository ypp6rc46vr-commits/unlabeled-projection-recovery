import Check119.Hept52Parity
import Check119.HeptTri52
import Check119.Q122Prices
set_option maxHeartbeats 1000000
namespace Hept52.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h : Perm 6}

theorem six (c : Case v X Y σ) (r : dim X Y=6)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) (ex : ∃ i,rank X Y (σ i)=2) : False := by
  have hd := c.hd
  have m := c.m
  let S := univ.filter fun i => rank X Y (σ i)=2
  have k (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have l : 3*Fintype.card I ≤ (∑ i,rank X Y (σ i))+S.card := Q122.cost_lb _ 2 pos
  obtain ⟨i,hi⟩ := ex
  have ne : S.Nonempty := ⟨i,by simp [S,hi]⟩
  have w := c.cap (σ i)
  rw [r,hi,show price 6 6 6 2=20 by decide] at w
  obtain ⟨a,ha,b,hb,e⟩ := far c.edge S 4 (by omega) ne
  have pair (x) (hx : x ∈ S) (y) (hy : y ∈ S) (t : meet (σ x) (σ y) ≤ 4) :
      3 ≤ meet (σ x) (σ y) ∧ (∑ i,rank X Y (σ i)) < d*6+10 := by
    have u : count (dual X Y (σ x))=5 := by have := count_dual X Y (σ x);have := k x hx;omega
    have v : count (dual X Y (σ y))=5 := by have := count_dual X Y (σ y);have := k y hy;omega
    obtain ⟨_,j,_,_,z,cap⟩ := two_bound c (σ x) (σ y)
    rw [r,u,v] at cap
    unfold meet at *
    have lb : 3 ≤ count (dual X Y (σ x) ⊓ dual X Y (σ y)) := by omega
    have ub := j.trans t
    interval_cases count (dual X Y (σ x) ⊓ dual X Y (σ y)) <;> unfold fee cost at cap <;> constructor <;> omega
  have first := (pair a ha b hb e).2
  obtain ⟨x,hx,y,hy,f⟩ : ∃ x ∈ S,∃ y ∈ S,meet (σ x) (σ y)<4 := by
    by_contra! all
    have := packing c.edge S all
    omega
  have z := (pair x hx y hy f.le).1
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
  obtain ⟨E,G,T⟩ := HeptTri52.actual c.cx c.cy r (σ x) (σ y) (σ z) xz yz
    (show meet (σ x) (σ y)=3 by omega) (k x hx) (k y hy) (k z hz)
  have cap := transfer (t:=6) c G T
  rw [r] at cap
  have := Q122.total_lb _ 2 pos
  omega
end Hept52.Case

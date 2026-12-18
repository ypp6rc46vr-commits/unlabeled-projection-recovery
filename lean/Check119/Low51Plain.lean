import Check119.Low51Param
import Check119.Triple51Pair
import Check119.Triple51Cert
namespace Low51
open P50 F51 Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem plain (c : Config v X Y σ) (hd : d=5) (hi : dim X Y ≤ 4)
    (no : ∀ i, rank X Y (σ i)≠1) : False := by
  subst d
  let p i := rank X Y (σ i)
  let S := univ.filter fun i => p i=2
  let r := dim X Y
  have m : Fintype.card I=13 := c.m
  have rr : r=3 ∨ r=4 := by unfold r;have := c.middle;omega
  have eq (i) (hi : i ∈ S) : rank X Y (σ i)=2 := (mem_filter.mp hi).2
  have p2 (i) : 2 ≤ p i := Nat.lt_of_le_of_ne (c.pos _) (no i).symm
  have lo : 3*Fintype.card I ≤ (∑ i,p i)+S.card := Q122.cost_lb p 2 p2
  have all := Q122.total_lb p 2 p2
  have q (i) : (∑ i,p i)<5*r+price 4 4 r (p i) := c.cap _
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega)
  have pa : 2 ≤ p a := p2 a
  have pb : p a ≤ 4 := (bounds X Y _ c.cx c.cy).2
  have t := q a
  have haveS : S.Nonempty := by
    apply card_pos.mp
    rcases rr with z|z <;> rw [z] at t <;> interval_cases p a <;> norm_num [price] at t <;> omega
  obtain ⟨u,hu⟩ := haveS
  have w := q u
  rw [show p u=2 from eq u hu] at w
  have k : 8 ≤ S.card := by
    rcases rr with z|z <;> rw [z] at w <;> norm_num [price] at w <;> omega
  obtain ⟨i,hi,j,hj,le⟩ := Triple51.pair c.edge S (by omega)
  obtain ⟨pos,b,small,_,_,sum⟩ := two_bound c (σ i) (σ j)
  have di : count (dual X Y (σ i))=3 := by have := count_dual X Y (σ i);have := eq _ hi;omega
  have dj : count (dual X Y (σ j))=3 := by have := count_dual X Y (σ j);have := eq _ hj;omega
  have fee' (e x : ℕ) (w : x≤e) (h : e≤3) (z : 1≤x) : fee 3 3 3 e x ≤ 11 ∧ fee 4 3 3 e x ≤ 9 := by
    have : x≤3 := w.trans h
    interval_cases x <;> unfold fee cost <;> omega
  have f := fee' _ _ b le pos
  rw [di,dj] at sum
  rcases rr with z|z
  · change dim X Y = 3 at z
    rw [z] at sum
    have bound : (∑ i,p i)<5*3+11 := sum.trans_le (Nat.add_le_add_left f.1 _)
    omega
  change dim X Y = 4 at z
  rw [z] at sum
  have bound : (∑ i,p i)<5*4+9 := sum.trans_le (Nat.add_le_add_left f.2 _)
  have big : 3*5-4 ≤ S.card := by omega
  obtain ⟨E,gen,cost⟩ := Triple51.cert c.cx c.cy z c.hd c.edge big
  have cut := transfer (t:=6) c gen cost
  rw [z] at cut
  change (∑ i,p i)<5*4+6 at cut
  omega
end Low51

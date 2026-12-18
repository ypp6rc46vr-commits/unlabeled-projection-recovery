import Check119.HexAxis52Pair
import Check119.Hex52Base
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HexAxis52
open Hex52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}
variable {g h : Perm 5}

def free (X Y : Side 5 d) (g : Perm 5) (σ : I → Perm 5) : Finset I :=
  univ.filter fun i => rank X Y (σ i)=2 ∧ ¬ line X Y g ≤ line X Y (σ i)

theorem mem_free (i) : i ∈ free X Y g σ ↔
    rank X Y (σ i)=2 ∧ ¬line X Y g ≤ line X Y (σ i) := by simp [free]

theorem lower (c : Case v X Y σ) (g : Perm 5)
    (only : ∀ i,rank X Y (σ i)=1 → line X Y (σ i)=line X Y g) :
    2*(3*d-1) ≤ (∑ i,rank X Y (σ i)) + (d-1) ∧
    3*(3*d-1) ≤ (∑ i,rank X Y (σ i)) + 2*(d-1) + (free X Y g σ).card := by
  let A := univ.filter fun i => line X Y g ≤ line X Y (σ i)
  let B := free X Y g σ
  have cap := c.axis_cap g A (fun i h => (mem_filter.mp h).2)
  have low (i) : 2 ≤ rank X Y (σ i) + (if i ∈ A then 1 else 0) ∧
      3 ≤ rank X Y (σ i) + (if i ∈ A then 2 else 0) + (if i ∈ B then 1 else 0) := by
    have := c.pos (σ i)
    by_cases h : i ∈ A
    · rw [if_pos h,if_pos h];omega
    rw [if_neg h,if_neg h]
    have n : ¬ line X Y g ≤ line X Y (σ i) := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    have z : rank X Y (σ i)≠1 := fun k => n (only i k).ge
    by_cases e : rank X Y (σ i)=2
    · rw [if_pos (show i ∈ B from (mem_free _).mpr ⟨e,n⟩)];omega
    omega
  have u := sum_le_sum (s:=univ) fun i _ => (low i).1
  have w := sum_le_sum (s:=univ) fun i _ => (low i).2
  simp only [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,sum_ite_mem,univ_inter,mul_one] at u w
  unfold B at w
  omega

theorem four_cost (c : Case v X Y σ) (r : dim X Y=4) (a : rank X Y g=1)
    (b : rank X Y h=2) (n : ¬line X Y g ≤ line X Y h) :
    (∑ i,rank X Y (σ i)) < d * 4 + 8 := by
  obtain ⟨_,j,_,_,t,w⟩ := two_bound c g h
  have e := limit (separate c a n)
  have q := count_dual X Y g
  have v' := count_dual X Y h
  rw [r,show count (dual X Y g)=5 by omega,show count (dual X Y h)=4 by omega] at w
  apply lt_of_lt_of_le w
  apply Nat.add_le_add_left
  have lo : 2 ≤ count (dual X Y g ⊓ dual X Y h) := by omega
  have hi := j.trans e
  interval_cases count (dual X Y g ⊓ dual X Y h) <;> unfold fee cost <;> omega

theorem four (c : Case v X Y σ) (r : dim X Y=4) (a : rank X Y g=1)
    (only : ∀ i,rank X Y (σ i)=1 → line X Y (σ i)=line X Y g) : False := by
  obtain ⟨p,q⟩ := lower c g only
  have cap := c.cap g
  rw [r,a,show price 5 5 4 1=12 by decide] at cap
  have := c.hd
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (free X Y g σ).card by omega)
  obtain ⟨b,n⟩ := (mem_free _).mp hi
  have := four_cost c r a b n
  omega

theorem six (c : Case v X Y σ) (r : dim X Y=6) (a : rank X Y g=1)
    (only : ∀ i,rank X Y (σ i)=1 → line X Y (σ i)=line X Y g) : False := by
  obtain ⟨_,q⟩ := lower c g only
  have cap := c.cap g
  rw [r,a,show price 5 5 6 1=4 by decide] at cap
  have := c.hd
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (free X Y g σ).card by omega)
  obtain ⟨b,n⟩ := (mem_free _).mp hi
  obtain ⟨_,j,_,_,t,_⟩ := two_bound c g (σ i)
  have := limit (separate c a n)
  have := count_dual X Y g
  have := count_dual X Y (σ i)
  omega

end
end HexAxis52
#print axioms HexAxis52.mem_free
#print axioms HexAxis52.lower
#print axioms HexAxis52.four_cost
#print axioms HexAxis52.four
#print axioms HexAxis52.six

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Check119.DirectBox52Base
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


theorem lower (S : Finset J) (nz : ∃ x,T x≠0) (zero : ∀ j ∈ S,line T j) :
    2^S.card ≤ mass T := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    obtain ⟨x,h⟩ := nz
    have l : 0 < (T x).natAbs := Int.natAbs_pos.mpr h
    simp only [card_empty,pow_zero]
    exact l.trans_le (single_le_sum (f:=fun x => (T x).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ x))
  | @insert i S n ih =>
    rw [card_insert_of_notMem n,pow_succ,mass_split T i]
    have m := atLeastTwo nz (zero i (mem_insert_self _ _))
    have bound (u) (hu : u ∈ vals T i) : 2^S.card ≤ mass (pin T i u) :=
      ih (pin_nz hu) (fun j hj => pin_line (fun e : j=i => n (e ▸ hj)) (zero j (mem_insert_of_mem hj)) u)
    have h := sum_le_sum bound
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ m).trans h

theorem sliceLower (S : Finset J) (zero : ∀ j ∈ S,line T j)
    (hu : u ∈ vals T i) : 2^(S.erase i).card ≤ mass (pin T i u) :=
  lower _ (pin_nz hu) (fun j hj => pin_line (mem_erase.mp hj).1 (zero j (mem_erase.mp hj).2) _)

theorem budget (S : Finset J) (zero : ∀ j ∈ S,line T j) (i : J) :
    (vals T i).card * 2^(S.erase i).card ≤ mass T := by
  rw [mass_split T i]
  have h := sum_le_sum (s:=vals T i) (fun _ m => sliceLower S zero m)
  rwa [sum_const,nsmul_eq_mul,Nat.cast_id] at h

omit [Fintype J] in
theorem twicePow (S : Finset J) (h : i ∈ S) : 2^S.card = 2^(S.erase i).card * 2 := by
  nth_rw 1 [←card_erase_add_one h]
  rw [pow_succ]

theorem binary (S : Finset J) (nz : ∃ x,T x≠0) (zero : ∀ j ∈ S,line T j)
    (small : 2*mass T < 3*2^S.card) (i) (hi : i ∈ S) : (vals T i).card=2 := by
  have low := atLeastTwo nz (zero i hi)
  rw [twicePow S hi] at small
  by_contra! bad
  have b := (Nat.mul_le_mul_right _ (show 3≤(vals T i).card by omega)).trans (budget S zero i)
  omega

theorem ternary (zero : ∀ j,line T j) (many : ∀ j,3≤(vals T j).card)
    (lt : mass T < 2^(Fintype.card J+1)) (i : J) : (vals T i).card=3 := by
  rw [←card_univ,pow_succ,twicePow _ (mem_univ i)] at lt
  have low := many i
  by_contra! bad
  have b := (Nat.mul_le_mul_right _ (show 4≤(vals T i).card by omega)).trans
    (budget univ (fun j _ => zero j) i)
  omega

end DirectBox52
#print axioms DirectBox52.lower
#print axioms DirectBox52.sliceLower
#print axioms DirectBox52.budget
#print axioms DirectBox52.twicePow
#print axioms DirectBox52.binary
#print axioms DirectBox52.ternary

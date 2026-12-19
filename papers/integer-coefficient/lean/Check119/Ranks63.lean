import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Ranks63
open Finset
set_option maxHeartbeats 1200000

def B (q t : ℕ) : ℝ := ∑ i ∈ range (t+1), (q.choose i : ℝ)
theorem next (q t : ℕ) : B q (t+1) = B q t + q.choose (t+1) := by
  unfold B
  rw [sum_range_succ]

theorem pascal (q t : ℕ) (ht : t ≤ q) :
    (t+1:ℝ)*B q (t+1) = (q+1-(t:ℝ))*B q t + 2*∑ i ∈ range t, B q i := by
  induction t with
  | zero => simp [B, sum_range_succ]; ring
  | succ t ih =>
    have r := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq q (t+1))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht] at r
    push_cast at r ⊢
    rw [next q (t+1), sum_range_succ]
    linear_combination r + ih (by omega) + ((t:ℝ) + 1 - q) * (next q t)

theorem combine {q t s D E u v : ℝ}
    (a : D ≤ (t+1)*u-(s+v)) (b : E ≤ t*v-s)
    (c : q*v ≤ D+E) : (q+1-t)*v+2*s ≤ (t+1)*u := by linarith

def ranks (q : ℕ) (h : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, t < q → ((q:ℝ)+1-t)*h t+2*∑ i ∈ range t,h i ≤ ((t:ℝ)+1)*h (t+1)

theorem grow (q t : ℕ) (ht : t < q) (h : ℕ → ℝ) (z : h 0 = 1) (rec : ranks q h)
    (u v : ℝ) (bal : (q:ℝ)*v+2*(1-u-v)=0) (base : u*(q+1:ℝ)+v ≤ h 1) :
    u*B q (t+1)+v ≤ h (t+1) ∧
    u*(∑ i ∈ range (t+1),B q i)+v*((t:ℝ)+1)+(1-u-v) ≤ ∑ i ∈ range (t+1),h i := by
  induction t with
  | zero =>
    constructor
    · rw [next]; simpa [B,add_comm] using base
    · simp [B,z]
  | succ t ih =>
    obtain ⟨p,s⟩ := ih (by omega)
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < ((t+1:ℕ):ℝ)+1 by positivity)
      apply le_trans _ (rec _ ht)
      have d : 0 ≤ (q:ℝ)+1-((t+1:ℕ):ℝ) := by
        have : ((t+1:ℕ):ℝ) < q := by exact_mod_cast ht
        linarith
      have a := mul_le_mul_of_nonneg_left p d
      have b := pascal q (t+1) (by omega)
      push_cast at *
      linear_combination a + 2*s + u*b - bal
    · rw [sum_range_succ, sum_range_succ (f:=h)]
      push_cast
      linarith

theorem central (q a b : ℕ) (hab : q=a+b) :
    B q a + B q b = 2^q + (q.choose a:ℝ) := by
  have e : (∑ i ∈ range a, q.choose i) = ∑ i ∈ Ico (b+1) (q+1), q.choose i := by
    calc
      _ = ∑ i ∈ range a, q.choose (q-i) := sum_congr rfl fun i hi =>
        (Nat.choose_symm (by have := mem_range.mp hi; omega)).symm
      _ = _ := by
        rw [range_eq_Ico, sum_Ico_reflect _ _ (by omega)]
        congr
        omega
  have u := sum_range_add_sum_Ico (fun i => q.choose i) (show b+1≤q+1 by omega)
  rw [←e,Nat.sum_range_choose] at u
  unfold B
  rw [sum_range_succ]
  have v := congrArg (Nat.cast (R:=ℝ)) u
  push_cast at v
  linarith

theorem middle (q : ℕ) : (2:ℝ)^q ≤ (q+1:ℝ) * q.choose (q/2) := by
  have w : 2^q ≤ (q+1) * q.choose (q/2) := by
    rw [←Nat.sum_range_choose]
    simpa using sum_le_sum (s:=range (q+1)) (fun i _ => Nat.choose_le_middle i q)
  exact_mod_cast w

theorem strong (q : ℕ) (hq : 3 ≤ q) (h : ℕ → ℝ) (z : h 0 = 1) (rec : ranks q h)
    (base : 2*(q+1:ℝ) ≤ h 1) :
    (2:ℝ)^(q+1) ≤ h (q/2) + h (q-q/2) := by
  let D := (q:ℝ)*(q-1:ℝ)
  have l : (3:ℝ) ≤ q := by exact_mod_cast hq
  have d : (q:ℝ)+1 ≤ D-1 := by
    unfold D
    nlinarith
  have p : 0 < D := by linarith
  let u := 2-2/D
  let v := 2*(q+1:ℝ)/D
  have bal : (q:ℝ)*v+2*(1-u-v)=0 := by unfold u v; field_simp; unfold D; ring
  have init : u*(q+1:ℝ)+v ≤ h 1 := by
    apply le_trans _ base
    unfold u v
    exact le_of_eq (by ring)
  have part (a : ℕ) (x : 1 ≤ a) (y : a ≤ q) : u*B q a + v ≤ h a := by
    cases a with
    | zero => omega
    | succ t => exact (grow q t (by omega) h z rec u v bal init).1
  have k := add_le_add (part (q/2) (by omega) (by omega)) (part (q-q/2) (by omega) (by omega))
  apply le_trans _ k
  rw [add_add_add_comm, ← mul_add, central _ _ _ (by omega),pow_succ]
  have g := (middle q).trans (mul_le_mul_of_nonneg_right d
    (show (0:ℝ) ≤ q.choose (q/2) by positivity))
  unfold u v
  field_simp
  linarith

theorem fibre {X Y : Type} (π : X → Y) (l f : X → ℝ)
    (sep : Function.Injective l) (many : ∀ x, ∃ y, y ≠ x ∧ π y = π x)
    (flat : ∀ x y, π x = π y → f x = f y)
    (mul : ∀ x y, π x = π y → l x*f x=l y*f y) : f = 0 := by
  ext x
  obtain ⟨y,ne,eq⟩ := many x
  have k := mul y x eq
  rw [flat y x eq] at k
  exact (mul_eq_zero.mp (show (l y-l x)*f x=0 by rw [sub_mul,k,sub_self])).resolve_left
    (sub_ne_zero.mpr (fun h => ne (sep h)))

-- The increments on the left may be negative.
theorem bridge (q : ℕ) (h D : ℕ → ℝ) (z : D 0 = 0)
    (inc : ∀ t : ℕ, t < q → D (t+1)-D t ≤ ((t:ℝ)+1)*(h (t+1)-h t))
    (low : ∀ t : ℕ, t < q → q*h t ≤ D (t+1)+D t) : ranks q h := by
  have up (t : ℕ) (ht : t ≤ q) : D t ≤ t*h t-∑ i ∈ range t,h i := by
    induction t with
    | zero => simp [z]
    | succ t ih =>
      rw [sum_range_succ]
      push_cast
      linarith [inc t ht,ih (by omega)]
  intro t ht
  have a := up (t+1) ht
  rw [sum_range_succ] at a
  push_cast at a
  exact combine a (up t ht.le) (low t ht)

theorem support (q : ℕ) (h D : ℕ → ℝ) (z : D 0 = 0) (one : h 0 = 1)
    (inc : ∀ t : ℕ, t < q → D (t+1)-D t ≤ ((t:ℝ)+1)*(h (t+1)-h t))
    (low : ∀ t : ℕ, t < q → q*h t ≤ D (t+1)+D t)
    (base : 2*(q+1:ℝ) ≤ h 1) (N : ℕ)
    (pair : ∀ i j : ℕ, i+j=q → h i+h j ≤ N) : 2^(q+1) ≤ N := by
  suffices (2:ℝ)^(q+1) ≤ N by exact_mod_cast this
  by_cases hq : 3 ≤ q
  · exact (strong q hq h one (bridge q h D z inc low) base).trans (pair _ _ (by omega))
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · change (2:ℝ)^1 ≤ ↑N; linarith [pair 0 0 rfl]
  · change (2:ℝ)^2 ≤ ↑N; norm_num at base; linarith [pair 0 1 rfl]
  · change (2:ℝ)^3 ≤ ↑N; norm_num at base; linarith [pair 1 1 rfl]
end Ranks63
end

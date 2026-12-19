import Check119.OAIntCoeff
import Mathlib.Data.Nat.Size
namespace OAIntCoeff119
open Finset OADistance119

def pad (D : ℕ) : ℕ → Eval ℕ → Eval ℕ
  | 0, v => v
  | j+1,v => op (· * ·) (lit D) (pad D j v)

theorem pad_val (D j : ℕ) (v : Eval ℕ) : (pad D j v).val = D^j * v.val := by
  induction j with
  | zero => simp [pad]
  | succ j ih => simp only [pad,op,lit,ih,pow_succ',mul_assoc]

theorem pad_ops (D j : ℕ) (v : Eval ℕ) : (pad D j v).ops = v.ops + j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pad,op,lit,ih,add_assoc]

theorem pad_peak {D B : ℕ} (hd : 0 < D) (hb : 0 < B) (j : ℕ) {v : Eval ℕ}
    (h : v.val ≤ B ∧ v.peak ≤ B) :
    (pad D j v).val ≤ (2*D)^j*B ∧ (pad D j v).peak ≤ (2*D)^j*B := by
  induction j with
  | zero => simpa [pad] using h
  | succ j ih =>
    have z := Nat.mul_le_mul_left D ih.1
    have pos : 0 < (2*D)^j*B := Nat.mul_pos (Nat.pow_pos (by omega)) hb
    have dd := Nat.le_mul_of_pos_right D pos
    have bb := Nat.le_mul_of_pos_left ((2*D)^j*B) hd
    rw [pow_succ',mul_assoc (2*D),mul_assoc 2]
    simp only [pad,op,lit]
    omega

variable {I P : Type}

def single (k m D : ℕ) (p : I → ℚ) (l : List I) : Eval ℕ :=
  let v := table k D p l
  pad D (m-l.length) ⟨v.val[k],v.ops,v.peak⟩

theorem single_eq (k m D : ℕ) (p : I → ℚ) (l : List I) (le : l.length ≤ m)
    (h : ∀ i ∈ l, Good D (p i)) :
    ((single k m D p l).val : ℚ) = (D:ℚ)^m * (calcCoeffs k p l)[k] := by
  simp only [single,pad_val,Nat.cast_mul,Nat.cast_pow,correct k D p l h,
    ← mul_assoc,← pow_add,Nat.sub_add_cancel le]

theorem single_cost (k m D : ℕ) (p : I → ℚ) (l : List I) (le : l.length ≤ m)
    (hd : 0 < D) (h : ∀ i ∈ l, Good D (p i)) :
    (single k m D p l).ops ≤ m*(2+(k+1)*3) ∧
    (single k m D p l).val ≤ (2*D)^m ∧ (single k m D p l).peak ≤ (2*D)^m := by
  have z := bound k D p l hd h
  refine ⟨?_,?_⟩
  · simp only [single,pad_ops,ops]
    have a := Nat.mul_le_mul_right ((k+1)*3) le
    simp only [mul_add]; omega
  · have e := pad_peak hd (Nat.pow_pos (n:=l.length) (by omega : 0 < 2*D)) (m-l.length)
      (v:=⟨(table k D p l).val[k],(table k D p l).ops,(table k D p l).peak⟩) ⟨z.2 _ _,z.1⟩
    rw [← pow_add,Nat.sub_add_cancel le] at e
    exact e

/-- One addition starting at zero for each term. Summing per-term peak
bounds also bounds every partial sum since all terms are nonnegative. -/
def total (S : Finset P) (f : P → Eval ℕ) : Eval ℕ :=
  let z := ∑ j ∈ S, let x := f j; (x.val,x.ops+1,max x.val x.peak)
  ⟨z.1,z.2.1,z.2.2⟩

theorem total_val (S : Finset P) (f : P → Eval ℕ) : (total S f).val = ∑ j ∈ S,(f j).val := by
  simp [total,Prod.fst_sum]

theorem total_cost (S : Finset P) (f : P → Eval ℕ) (w B : ℕ)
    (h : ∀ j ∈ S,(f j).ops ≤ w ∧ (f j).val ≤ B ∧ (f j).peak ≤ B) :
    (total S f).ops ≤ S.card*(w+1) ∧ (total S f).peak ≤ S.card*B := by
  simp only [total,Prod.fst_sum,Prod.snd_sum]
  constructor
  · exact (sum_le_sum (s:=S) (fun j hj => Nat.add_le_add_right (h j hj).1 1)).trans
      (by simp)
  · exact (sum_le_sum (s:=S) (fun j hj => max_le (h j hj).2.1 (h j hj).2.2)).trans
      (by simp)

theorem peak_bits {q m s : ℕ} (hq : q ≤ s) :
    s^2*(2*q.factorial)^m ≤ 2^(2*s+(1+s*s)*m) := by
  have z : q.factorial ≤ 2^(s*s) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left
      (hq.trans Nat.lt_two_pow_self.le) _).trans (Nat.pow_le_pow_right (by positivity) hq))
  rw [pow_add,pow_mul (2:ℕ) (1+s*s),pow_add,pow_one,mul_comm 2 s,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ z) _)
end OAIntCoeff119
#print axioms OAIntCoeff119.pad_peak
#print axioms OAIntCoeff119.single_eq
#print axioms OAIntCoeff119.single_cost
#print axioms OAIntCoeff119.total_val
#print axioms OAIntCoeff119.total_cost
#print axioms OAIntCoeff119.peak_bits

import Check119.OARankStep
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size

open OARankStep119
namespace OARankDP119

/-- A complete rank row and its arithmetic work counter. -/
structure Row where
  vals : List ℕ
  ops : ℕ
  deriving Repr

def tab (a : ℕ) : ℕ → (ℕ → ℕ) → List ℕ
  | 0, _ => []
  | n+1, f => f a :: tab (a+1) n f

/-- Repeated multiplication with explicit operation count. -/
def power (q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let p := power q n; (p.1*q,p.2+1)

def cell (B C M : ℕ) (use : Bool) (w x y : ℕ) : ℕ :=
  if use then C * (w*x + (B-w)*y) else M*x

/-- w tracks q^a. The successor score is read at the head of the remaining
suffix, with a zero sentinel at rank b where its coefficient vanishes. -/
def sweep (q B C M : ℕ) (use : Bool) (w : ℕ) : List ℕ → Row
  | [] => ⟨[],0⟩
  | x :: xs =>
    let y := xs.headD 0
    let v := cell B C M use w x y
    let r := sweep q B C M use (w*q) xs
    ⟨v :: r.vals, r.ops + (if use then 6 else 2)⟩

def rows (q b B C M : ℕ) (f : ℕ → ℕ) : List Bool → Row
  | [] => ⟨tab 0 (b+1) f,0⟩
  | use :: rest =>
    let r := rows q b B C M f rest
    let s := sweep q B C M use 1 r.vals
    ⟨s.vals,r.ops + s.ops⟩

/-- For b ≤ h, B=q^b, C=q^(h-b) and M=q^h. Costs count scalar arithmetic
including the power updates, excluding table bookkeeping and terminal calls. -/
def dp (q h b : ℕ) (f : ℕ → ℕ) (flags : List Bool) : Row :=
  let p := power q b
  let r := power q (h-b)
  let v := rows q b p.1 r.1 (p.1*r.1) f flags
  ⟨v.vals,p.2+r.2+1+v.ops⟩

def eval (q h b : ℕ) (f : ℕ → ℕ) (flags : List Bool) (a : ℕ) :=
  (dp q h b f flags).vals.getD a 0

theorem power_exact (q n : ℕ) : power q n = (q^n,n) := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power,ih,pow_succ]

theorem tab_read (a i n : ℕ) (f : ℕ → ℕ) (hi : i < n) :
    (tab a n f).getD i 0 = f (a+i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [tab]
    | succ i =>
      change (tab (a+1) n f).getD i 0 = _
      rw [ih _ _ (by omega),show a+1+i=a+i.succ by omega]

theorem sweep_exact (q b C M : ℕ) (use : Bool) (f : ℕ → ℕ) (a n : ℕ)
    (h : a+n = b+1) :
    (sweep q (q^b) C M use (q^a) (tab a n f)).vals =
      tab a n (fun k => cell (q^b) C M use (q^k) (f k) (f (k+1))) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [tab,sweep,tab]
    dsimp only
    rw [← pow_succ,ih (a+1) (by omega)]
    cases n with
    | zero =>
      have e : a = b := by omega
      simp [tab,cell,e]
    | succ n => rfl

theorem rows_exact (q h b : ℕ) (f : ℕ → ℕ) (n : ℕ) (test : Fin n → Bool) :
    (rows q b (q^b) (q^(h-b)) (q^h) f (List.ofFn test)).vals =
      tab 0 (b+1) (future q h b f n test) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,rows]
    dsimp only
    rw [ih]
    simpa only [pow_zero,cell,future] using
      sweep_exact q b (q^(h-b)) (q^h) (test 0)
        (future q h b f n (fun i => test i.succ)) 0 (b+1) (by omega)

theorem dp_exact (q h b : ℕ) (hb : b ≤ h) (f : ℕ → ℕ) (n : ℕ) (test : Fin n → Bool) :
    (dp q h b f (List.ofFn test)).vals = tab 0 (b+1) (future q h b f n test) := by
  simp only [dp,power_exact,← pow_add,Nat.add_sub_of_le hb,rows_exact]

theorem eval_exact (q h b : ℕ) (hb : b ≤ h) (f : ℕ → ℕ) (n : ℕ) (test : Fin n → Bool)
    (a : ℕ) (ha : a ≤ b) :
    eval q h b f (List.ofFn test) a = future q h b f n test a := by
  rw [eval,dp_exact q h b hb,tab_read _ _ _ _ (by omega),zero_add]

end OARankDP119
#print axioms OARankDP119.power_exact
#print axioms OARankDP119.tab_read
#print axioms OARankDP119.sweep_exact
#print axioms OARankDP119.rows_exact
#print axioms OARankDP119.dp_exact
#print axioms OARankDP119.eval_exact

namespace OARankDP119
theorem tab_length (a n : ℕ) (f : ℕ → ℕ) : (tab a n f).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [tab,ih]

theorem sweep_work (q B C M w : ℕ) (use : Bool) (xs : List ℕ) :
    let r := sweep q B C M use w xs
    r.vals.length = xs.length ∧ r.ops = xs.length * (if use then 6 else 2) := by
  induction xs generalizing w with
  | nil => simp [sweep]
  | cons x xs ih =>
    obtain ⟨l,e⟩ := ih (w*q)
    cases use <;> simp [sweep,l,e,Nat.succ_mul]

def perColumn : List Bool → ℕ
  | [] => 0
  | use :: rest => perColumn rest + (if use then 6 else 2)

theorem perColumn_le (flags : List Bool) : perColumn flags ≤ flags.length * 6 := by
  induction flags with
  | nil => simp [perColumn]
  | cons use rest ih =>
    rw [perColumn,List.length_cons]
    split <;> omega

theorem rows_work (q b B C M : ℕ) (f : ℕ → ℕ) (flags : List Bool) :
    let r := rows q b B C M f flags
    r.vals.length = b+1 ∧ r.ops = (b+1)*perColumn flags := by
  induction flags with
  | nil => simp [rows,tab_length,perColumn]
  | cons use rest ih =>
    obtain ⟨l,e⟩ := ih
    obtain ⟨ls,es⟩ := sweep_work q B C M 1 use (rows q b B C M f rest).vals
    simp only [rows,ls,es,l,e,perColumn,mul_add,and_self]

theorem dp_work (q h b : ℕ) (hb : b ≤ h) (f : ℕ → ℕ) (flags : List Bool) :
    let r := dp q h b f flags
    r.vals.length = b+1 ∧ r.ops = h+1+(b+1)*perColumn flags ∧
      r.ops ≤ h+1+(b+1)*(flags.length*6) := by
  obtain ⟨l,e⟩ := rows_work q b (q^b) (q^(h-b)) (q^b*q^(h-b)) f flags
  simp only [dp,power_exact,Nat.add_sub_of_le hb,l,e,true_and]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (perColumn_le flags)) _

/-- On this example the first three scores count failures to reach rank 2
after two independent binary columns. -/
example : (dp 2 2 2 (miss 2) [true,true]).vals = [10,4,0] := by decide
example : (dp 2 2 2 (miss 2) [true,false,true]).vals = [40,16,0] := by decide
example : (dp 2 3 2 (miss 2) [true,true]).vals = [40,16,0] := by decide

end OARankDP119
#print axioms OARankDP119.sweep_work
#print axioms OARankDP119.rows_work
#print axioms OARankDP119.dp_work

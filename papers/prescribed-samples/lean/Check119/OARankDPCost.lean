import Check119.OARankDPChoose
open OARankStep119
namespace OARankDP119

variable {T : Type}

/-- Sum of the actual arithmetic counters stored in the cache. -/
def work (d : List (T × Row)) := (d.map (fun p => p.2.ops)).sum

theorem work_bound (q h : ℕ) (b target : T → ℕ) (hb : ∀ j, b j ≤ h)
    (n : ℕ) (r : T → Fin n → Bool) (ts : List T) :
    work (tables q h b target (fun j => List.ofFn (r j)) ts) ≤
      ts.length * (h+1+(h+1)*(n*6)) := by
  induction ts with
  | nil => simp [work,tables]
  | cons j js ih =>
    have e := (dp_work q h (b j) (hb j) (miss (target j)) (List.ofFn (r j))).2.2
    rw [List.length_ofFn] at e
    simp only [tables,work,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.succ_mul js.length,Nat.add_comm _ (h+1+(h+1)*(n*6))]
    exact Nat.add_le_add (e.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.succ_le_succ (hb j))) _)) ih

/-- One cache for every column. Besides table construction, each candidate
uses one score addition per test and the minimum scan uses K-1 comparisons.
The operations internal to a rank update are accounted for separately. -/
def arithmetic (q h K : ℕ) (b target : T → ℕ) (ts : List T) :
    (n : ℕ) → (T → Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, tests =>
    let r (j : T) (i : Fin n) := tests j i.succ
    let d := tables q h b target (fun j => List.ofFn (r j)) ts
    work d + K*ts.length + (K-1) + arithmetic q h K b target ts n r

theorem arithmetic_bound (q h K : ℕ) (b target : T → ℕ) (hb : ∀ j, b j ≤ h)
    (ts : List T) (n : ℕ) (tests : T → Fin n → Bool) :
    arithmetic q h K b target ts n tests ≤
      n * (ts.length*(h+1+(h+1)*(n*6)) + K*ts.length + (K-1)) := by
  induction n with
  | zero => simp [arithmetic]
  | succ n ih =>
    let r (j : T) (i : Fin n) := tests j i.succ
    let c (k : ℕ) := ts.length*(h+1+(h+1)*(k*6)) + K*ts.length + (K-1)
    have mono : c n ≤ c (n+1) := by
      unfold c
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) _) _
    rw [arithmetic,Nat.succ_mul]
    rw [Nat.add_comm (n * _)]
    apply Nat.add_le_add
    · exact (Nat.add_le_add (Nat.add_le_add (work_bound q h b target hb n r ts)
        le_rfl) le_rfl).trans mono
    · exact (ih r).trans (Nat.mul_le_mul_left _ mono)

theorem score_bits (q h : ℕ) (hq : 0 < q) (b target : T → ℕ) (n : ℕ)
    (ts : List T) (r : T → Fin n → Bool) (a : T → ℕ)
    (hb : ∀ j, b j ≤ h) (ha : ∀ j, a j ≤ b j) :
    (score (tables q h b target (fun j => List.ofFn (r j)) ts) a).size ≤
      ts.length.size + (h*n)*q.size + 1 := by
  have e := score_bound q h hq b target n ts r a hb ha
  have k := Nat.mul_le_mul (Nat.lt_size_self ts.length).le
    (Nat.pow_le_pow_left (Nat.lt_size_self q).le (h*n))
  rw [← pow_mul,← pow_add,Nat.mul_comm q.size] at k
  exact (Nat.size_le_size (e.trans k)).trans_eq Nat.size_pow

end OARankDP119
#print axioms OARankDP119.work_bound
#print axioms OARankDP119.arithmetic_bound
#print axioms OARankDP119.score_bits

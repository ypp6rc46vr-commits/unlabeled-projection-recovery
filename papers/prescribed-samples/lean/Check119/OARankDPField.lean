import Check119.OARankDPMatrix
import Check119.OARankElimCost

open OARankStep119 OARankElim119
namespace OARankDP119

theorem sum_bound {T : Type} (l : List T) (f : T → ℕ) (k : ℕ)
    (h : ∀ j, f j ≤ k) : (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h j) ih

theorem budget_mono {b h : ℕ} (le : b ≤ h) : budget b ≤ budget h :=
  Nat.add_le_add (Nat.mul_le_mul le (Nat.mul_le_mul_right 2 le)) (Nat.succ_le_succ le)

variable {H T Q : Type} {E : T → Type} [Field Q] [DecidableEq Q]
  [Fintype H] [∀ j, Fintype (E j)] [∀ j, LinearOrder (E j)]
  (α : ∀ j, E j ↪ H)

/-- Cost of forcing this test state all the way from the start. Charging
this every time allows for an implementation without sharing of prior states. -/
def charge {n : ℕ} (tests : T → Fin (n+1) → Bool) (s : ∀ j, State (E j) Q)
    (paid : T → ℕ) (c : H → Q) (j : T) :=
  paid j + if tests j 0 then (run (s j) (c ∘ α j)).2 else 0

theorem charge_bound {n : ℕ} (tests : T → Fin (n+1) → Bool)
    (s : ∀ j, State (E j) Q) (S : ∀ j, Space (E j) Q)
    (hs : ∀ j, Rep (s j) (S j)) (paid : T → ℕ) (k : ℕ)
    (hp : ∀ j, paid j ≤ k * budget (Fintype.card H)) (c : H → Q) (j : T) :
    charge α tests s paid c j ≤ (k+1) * budget (Fintype.card H) := by
  rw [charge,Nat.succ_mul]
  apply Nat.add_le_add (hp j)
  split
  · exact ((hs j).bound _).trans (budget_mono (Fintype.card_le_of_injective _ (α j).injective))
  · exact Nat.zero_le _

variable [Fintype Q] (target : T → ℕ) (ts : List T) (x : H → Q) (xs : List (H → Q))

/-- Same choices as matrix. Charge every trial and a separate insertion for
the winner, including its history, whether or not that value is shared. -/
def fieldWork : (n : ℕ) → (T → Fin n → Bool) → (∀ j, State (E j) Q) → (T → ℕ) → ℕ
  | 0, _, _, _ => 0
  | n+1, tests, s, paid =>
    let m := fun j => echelon (E j) Q
    let c := (pick α m target ts x xs tests s).item
    let fees := charge α tests s paid
    let total := ((c :: x :: xs).map (fun y => (ts.map (fees y)).sum)).sum
    total + fieldWork n (fun j i => tests j i.succ) (advance α m tests s c) (fees c)

theorem fieldWork_bound (n : ℕ) (tests : T → Fin n → Bool)
    (s : ∀ j, State (E j) Q) (S : ∀ j, Space (E j) Q)
    (hs : ∀ j, Rep (s j) (S j)) (paid : T → ℕ) (k : ℕ)
    (hp : ∀ j, paid j ≤ k * budget (Fintype.card H)) :
    fieldWork α target ts x xs n tests s paid ≤
      n * ((xs.length + 2) * (ts.length * ((k+n) * budget (Fintype.card H)))) := by
  induction n generalizing s S paid k with
  | zero => simp [fieldWork]
  | succ n ih =>
    let m := fun j => echelon (E j) Q
    let c := (pick α m target ts x xs tests s).item
    let fees := charge α tests s paid
    have he := charge_bound α tests s S hs paid k hp
    have ea := advance_rep α m (fun j => echelon_valid (E j) Q) tests s S hs c
    have tail := ih (fun j i => tests j i.succ) _ _ ea (fees c) (k+1) (he c)
    rw [show k+1+n=k+n.succ by omega] at tail
    rw [fieldWork,Nat.succ_mul n,Nat.add_comm (n * _)]
    refine Nat.add_le_add ?_ tail
    exact sum_bound (c::x::xs) (fun y => (ts.map (fees y)).sum) _
      (fun y => sum_bound ts (fees y) _ (fun j => (he y j).trans
        (Nat.mul_le_mul_right _ (by omega))))

theorem matrix_field_bound (n : ℕ) (tests : T → Fin n → Bool) :
    fieldWork α target ts x xs n tests (fun _ => []) (fun _ => 0) ≤
      n * ((xs.length + 2) * (ts.length * (n * budget (Fintype.card H)))) := by
  simpa only [Nat.zero_add] using fieldWork_bound α target ts x xs n tests
    _ _ (fun _ => Rep.nil) (fun _ => 0) 0 (fun _ => Nat.zero_le _)

end OARankDP119
#print axioms OARankDP119.charge_bound
#print axioms OARankDP119.fieldWork_bound
#print axioms OARankDP119.matrix_field_bound

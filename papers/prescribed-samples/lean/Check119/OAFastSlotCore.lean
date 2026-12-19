import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Basic

namespace OAFastSlot119
open Finset

/-- A label is read from known only after its position has left rem. -/
structure State (V D : Type) where
  rem : Finset V
  known : V → D
  left : D → ℕ

namespace State
variable {V D : Type} [DecidableEq V] [DecidableEq D]

def start [Fintype V] (L : V → D) : State V D :=
  ⟨univ,L,fun d => (univ.filter fun i => L i = d).card⟩

def allow (s : State V D) (x : V) (d : D) : Prop := x ∈ s.rem ∧ 0 < s.left d

instance (s : State V D) (x : V) (d : D) : Decidable (s.allow x d) := by
  unfold allow
  infer_instance

def step (s : State V D) (x : V) (d : D) : State V D :=
  match s with
  | ⟨R,b,c⟩ => ⟨R.erase x, Function.update b x d, fun a => c a - if d = a then 1 else 0⟩

omit [DecidableEq V] in
@[simp] theorem start_rem [Fintype V] (L : V → D) : (start L).rem = univ := rfl

@[simp] theorem step_rem (s : State V D) (x : V) (d : D) :
    (s.step x d).rem = s.rem.erase x := rfl

@[simp] theorem step_known (s : State V D) (x : V) (d : D) :
    (s.step x d).known = Function.update s.known x d := rfl

@[simp] theorem step_left (s : State V D) (x : V) (d a : D) :
    (s.step x d).left a = s.left a - if d = a then 1 else 0 := rfl

variable [Fintype D] [AddCommGroup D]

/-- Probability of label(x) - label(y) = η. The pair numerator is counted in ℕ. -/
def prob (s : State V D) (x y : V) (η : D) : ℚ :=
  let r := s.rem.card
  if x = y then (if 0 = η then 1 else 0)
  else if x ∈ s.rem then
    if y ∈ s.rem then
      ((∑ a, s.left a * (s.left (a-η) - if η = 0 then 1 else 0) : ℕ) : ℚ) /
        ((r * (r-1) : ℕ) : ℚ)
    else (s.left (η + s.known y) : ℚ) / r
  else if y ∈ s.rem then (s.left (s.known x - η) : ℚ) / r
  else if s.known x - s.known y = η then 1 else 0

end State
end OAFastSlot119

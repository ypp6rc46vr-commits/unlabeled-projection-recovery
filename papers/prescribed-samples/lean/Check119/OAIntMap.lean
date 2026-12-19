import Check119.OAIntScore
import Check119.OAFastMapModel
import Check119.OAFastSlotBound

namespace OAIntCoeff119
open OADistance119 OAFastMap119 Finset

variable {I Q D U Z : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D] [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (b : I → Q) (code : U → I → Q) (mask : Z → I → D)
  (cols : List I)

def columns (p : Pair U Z) :=
  cols.filter fun i => decide (i ∈ eligible code b p.1.1 p.2.1)

def points (s : Table b D) : Eval ℕ :=
  total (pairs U Z) fun p =>
    single (Fintype.card I / 32) (Fintype.card I) (Fintype.card Q).factorial
      (prob b code mask s p) (columns b code cols p)

omit [Fintype I] [DecidableEq I] [Fintype U] [Fintype Z] [DecidableEq U] in
theorem valid {L : Base b D} {s : Table b D} (g : OAFastMap119.Good b L s)
    (p : Pair U Z) (i : I) :
    Good (Fintype.card Q).factorial (prob b code mask s p i) := by
  unfold prob
  split
  · exact ⟨(g i).prob_mem _ _ _,((g i).prob_den _ _ _).trans
      (Nat.factorial_dvd_factorial (Fintype.card_subtype_le _))⟩
  simp [Good]

theorem points_eq (h : cols.length ≤ Fintype.card I) {L : Base b D} {s : Table b D}
    (g : OAFastMap119.Good b L s) :
    ((points b code mask cols s).val : ℚ) =
      ((Fintype.card Q).factorial:ℚ)^Fintype.card I * value b code mask cols s := by
  rw [points,total_val,Nat.cast_sum,value,mul_sum]
  apply sum_congr rfl
  intro p _
  exact single_eq _ _ _ _ _ ((List.length_filter_le _ _).trans h)
    (fun i _ => valid b code mask g p i)

def quota (m s : ℕ) := s^2 * (m*(2+(m/32+1)*3)+1)
def width (m s : ℕ) := 2*s+(1+s*s)*m

theorem points_cost (h : cols.length ≤ Fintype.card I) {L : Base b D} {s : Table b D}
    (g : OAFastMap119.Good b L s) (hq : Fintype.card Q ≤ Fintype.card (U × Z)) :
    (points b code mask cols s).ops ≤ quota (Fintype.card I) (Fintype.card (U × Z)) ∧
    (points b code mask cols s).peak ≤ 2^width (Fintype.card I) (Fintype.card (U × Z)) := by
  have pc : (pairs U Z).card ≤ Fintype.card (U × Z)^2 := by
    refine (card_le_univ _).trans ?_
    rw [sq]
    exact le_of_eq (Fintype.card_prod _ _)
  unfold points
  have hh := total_cost (pairs U Z) (fun p =>
    single (Fintype.card I / 32) (Fintype.card I) (Fintype.card Q).factorial
      (prob b code mask s p) (columns b code cols p)) _ _
    (fun p _ => single_cost _ _ _ _ _ ((List.length_filter_le _ _).trans h)
      (Nat.factorial_pos _) (fun i _ => valid b code mask g p i))
  exact ⟨hh.1.trans (Nat.mul_le_mul_right _ pc),
    hh.2.trans ((Nat.mul_le_mul_right _ pc).trans (peak_bits hq))⟩

end OAIntCoeff119
#print axioms OAIntCoeff119.valid
#print axioms OAIntCoeff119.points_eq
#print axioms OAIntCoeff119.points_cost

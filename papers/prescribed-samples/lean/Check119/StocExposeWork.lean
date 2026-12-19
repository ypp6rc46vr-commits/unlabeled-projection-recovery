import Check119.StocExposeBits
import Mathlib.Algebra.BigOperators.Pi
namespace StocExpose119
open Finset

/-- Factorials and powers by repeated multiplication. The term also
charges k! times (u-k)!, division, two multiplications of the result,
two subtractions, the index addition and one call to the predicate. -/
def measuredTerm (n u c k : ℕ) (r : ℕ → Bool) : ℕ × ℕ :=
  (u.factorial / (k.factorial * (u-k).factorial) * (n-1)^(u-k) * (r (c+k)).toNat,
    u+k+(u-k)+(u-k)+8)

def sumMeter {I : Type} (E : Finset I) (f : I → ℕ × ℕ) : ℕ × ℕ :=
  ∑ i ∈ E, let z := f i; (z.1,z.2+1)

theorem sum_value {I : Type} (E : Finset I) (f : I → ℕ × ℕ) :
    (sumMeter E f).1 = ∑ i ∈ E,(f i).1 := by simp [sumMeter,Prod.fst_sum]

theorem sum_work {I : Type} (E : Finset I) (f : I → ℕ × ℕ) (w : ℕ)
    (le : ∀ i ∈ E,(f i).2 ≤ w) : (sumMeter E f).2 ≤ E.card*(w+1) := by
  simp only [sumMeter,Prod.snd_sum]
  exact (sum_le_card_nsmul _ _ (w+1) (fun i hi => Nat.succ_le_succ (le i hi))).trans
    (by rw [smul_eq_mul])

variable {m : ℕ} {ι Q D : Type} [Fintype ι] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]

/-- Two passes through the positions, one unit for status and one for
accumulation per pass. A table read in status is an abstract operation. -/
def rated (a b : Fin m → D) (u v : Fin m → Q) (r : ℕ → Bool) (s : State m Q D) :=
  let n := Fintype.card D
  let f := ∑ i, free (flags a b u v s i)
  let c := ∑ i, hits (flags a b u v s i)
  let z := sumMeter (range (f+1)) (fun k => measuredTerm n f c k r)
  (n^(m-f)*z.1, z.2+4*m+(m-f)+2)

def bound (m : ℕ) := (m+1)*(3*m+9)+5*m+2

theorem rated_spec (a b : Fin m → D) (u v : Fin m → Q) (r : ℕ → Bool) (s : State m Q D) :
    (rated a b u v r s).1 = score a b u v r s ∧ (rated a b u v r s).2 ≤ bound m := by
  constructor
  · simp only [rated,score,direct,sum_value,measuredTerm]
  let f := ∑ i, free (flags a b u v s i)
  let c := ∑ i, hits (flags a b u v s i)
  have le : f ≤ m := by
    apply (sum_le_card_nsmul _ _ (1:ℕ) (fun _ _ => by unfold free; split <;> omega)).trans
    simp
  have z := sum_work (range (f+1)) (fun k => measuredTerm (Fintype.card D) f c k r)
    (3*m+8) (fun k hk => by have := mem_range.mp hk; dsimp [measuredTerm]; omega)
  rw [card_range] at z
  have q := z.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))
  unfold bound
  exact Nat.add_le_add_right (by
    apply (Nat.add_le_add_right (Nat.add_le_add_right q (4*m)) (m-f)).trans
    change (m+1)*(3*m+9)+4*m+(m-f) ≤ (m+1)*(3*m+9)+5*m
    omega) _

end StocExpose119
#print axioms StocExpose119.sum_value
#print axioms StocExpose119.sum_work
#print axioms StocExpose119.rated_spec

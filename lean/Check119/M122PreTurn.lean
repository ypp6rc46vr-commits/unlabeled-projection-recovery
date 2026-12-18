import Check119.M122PreGrid
import Mathlib.Algebra.Polynomial.Reverse
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
variable {K : Type} [Field K] {D E : ℕ} {A B : Idx → K[X]}

def turn (D : ℕ) (c : K) (p : K[X]) := reflect D (p.comp (X+C c))
theorem turn_add (D : ℕ) (c : K) (p q : K[X]) :
    turn D c (p+q) = turn D c p + turn D c q := by
  rw [turn,add_comp,reflect_add];rfl
theorem turn_sub (D : ℕ) (c : K) (p q : K[X]) :
    turn D c (p-q) = turn D c p - turn D c q := by
  rw [turn,sub_comp,reflect_sub];rfl
theorem turn_mul (c : K) {p q : K[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    turn (D+E) c (p*q) = turn D c p * turn E c q := by
  unfold turn
  rw [mul_comp,reflect_mul _ _ (by simpa [natDegree_comp] using hp : (p.comp (X+C c)).natDegree ≤ D)
    (by simpa [natDegree_comp] using hq : (q.comp (X+C c)).natDegree ≤ E)]

theorem turn_full {c : K} {p : K[X]} (hp : p.natDegree ≤ D) (nz : p.eval c ≠ 0) :
    (turn D c p).natDegree = D := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [turn,coeff_reflect,←revAtFun_eq,revAtFun,if_neg hi.not_ge]
    exact coeff_eq_zero_of_natDegree_lt ((show (p.comp (X+C c)).natDegree ≤ D by
      simpa [natDegree_comp] using hp).trans_lt hi)
  · rw [turn,coeff_reflect,revAt_le (le_rfl),Nat.sub_self,coeff_zero_eq_eval_zero,eval_comp]
    simpa using nz

theorem turn_zero {c x : K} {p : K[X]} (hp : p.natDegree ≤ D)
    (hz : p.eval x = 0) (xn : x-c ≠ 0) : (turn D c p).eval (x-c)⁻¹ = 0 := by
  letI := invertibleOfNonzero xn
  have aux := eval₂_reflect_eq_zero_iff (RingHom.id K) (x-c) D (p.comp (X+C c))
    (by simpa [natDegree_comp] using hp)
  simpa [turn,invOf_eq_inv,eval₂_at_apply,eval_comp,hz] using aux.mpr (by simp [eval_comp,hz])

theorem degree_sqs (nd : ∀ i,(A i).natDegree ≤ D) (i : Idx) :
    (sqs A i).natDegree ≤ D+D := by
  rw [sqs,sq];exact (natDegree_mul_le ..).trans (Nat.add_le_add (nd i) (nd i))

theorem diff_degree (nd : ∀ i,(A i).natDegree ≤ D) (md : ∀ i,(B i).natDegree ≤ D) :
    (diff A B).natDegree ≤ (D+D)+(D+D) :=
  (natDegree_sub_le ..).trans (max_le (pair_degree _ (degree_sqs nd)) (pair_degree _ (degree_sqs md)))

theorem turn_pair (c : K) (nd : ∀ i,(A i).natDegree ≤ D) :
    turn ((D+D)+(D+D)) c (pair (sqs A)) = pair (sqs (turn D c ∘ A)) := by
  simp only [pair,turn_add,turn_mul c (degree_sqs nd _) (degree_sqs nd _)]
  simp only [sqs,sq,Function.comp_apply,turn_mul c (nd _) (nd _)]

theorem turn_sums (c : K) (nd : ∀ i,(A i).natDegree ≤ D) :
    turn (D+D) c (∑ i,sqs A i) = ∑ i,sqs (turn D c ∘ A) i := by
  simp [Idx,Fin.sum_univ_succ,sqs,sq,turn_add,turn_mul c (nd _) (nd _)]

theorem turn_prod (c : K) (nd : ∀ i,(A i).natDegree ≤ D) :
    turn (D+(D+D)) c (∏ i,A i) = ∏ i, turn D c (A i) := by
  simp [Idx,Fin.prod_univ_succ]
  rw [turn_mul c (nd 0) ((natDegree_mul_le ..).trans (Nat.add_le_add (nd 1) (nd 2))),
    turn_mul c (nd 1) (nd 2)]
end M122Pre
#print axioms M122Pre.turn_full
#print axioms M122Pre.turn_zero
#print axioms M122Pre.turn_pair
#print axioms M122Pre.turn_prod

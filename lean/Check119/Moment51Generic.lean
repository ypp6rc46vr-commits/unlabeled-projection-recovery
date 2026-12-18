import Check119.Q122Moment
import Check119.P50Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
set_option maxHeartbeats 800000
namespace Moment51
noncomputable section
open Finset Cube122 Tri119 Q122
variable {d : ℕ} {I K : Type} [Fintype I] [Fintype K]

theorem squareSum (X : K → Space d) (w : Space d) :
    (∑ a,(pairing d w (X a))^2) =
      ∑ p : Pairs d, w p.val.1 * w p.val.2 * ∑ a, coeff (X a) p := by
  simp_rw [Q122.expand,mul_sum]
  exact sum_comm

theorem coefficients (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (rows : Fintype.card (Pairs d) ≤ Fintype.card I) (X Y : K → Space d)
    (σ : I → Equiv.Perm K) (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i) :
    ∀ p : Pairs d, (∑ a, coeff (X a) p) = ∑ a, coeff (Y a) p := by
  let f (p : Pairs d) := (∑ a, coeff (X a) p) - ∑ a, coeff (Y a) p
  have z : f = 0 := by
    apply quad v alg rows
    intro i
    let w (j) := v (i,j)
    have e (a) : pairing d w (X a) = pairing d w (Y (σ i a)) := h i a
    have m : (∑ a,(pairing d w (X a))^2) = ∑ a,(pairing d w (Y a))^2 := by
      simp_rw [e]
      exact Equiv.sum_comp (σ i) (fun a => (pairing d w (Y a))^2)
    rw [squareSum,squareSum] at m
    simp only [f,mul_sub,sum_sub_distrib,sub_eq_zero]
    exact m
  exact fun p => sub_eq_zero.mp (congrFun z p)

theorem ordered (X Y : K → Space d)
    (e : ∀ p : Pairs d, (∑ a,coeff (X a) p) = ∑ a,coeff (Y a) p)
    (i j : Fin d) (le : i ≤ j) :
    (∑ a, X a i * X a j) = ∑ a, Y a i * Y a j := by
  have u := e ⟨(i,j),le⟩
  rcases le.eq_or_lt with rfl|lt
  · simpa [coeff] using u
  have t (x : Space d) : coeff x ⟨(i,j),le⟩ = 2 * (x i*x j) := by simp [coeff,lt];ring
  simp only [t,← mul_sum] at u
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) u

theorem generic (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (rows : Fintype.card (Pairs d) ≤ Fintype.card I) (X Y : K → Space d)
    (σ : I → Equiv.Perm K) (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i) :
    ∀ i j, (∑ a, X a i * X a j) = ∑ a, Y a i * Y a j := by
  have q := ordered X Y (coefficients v alg rows X Y σ h)
  intro i j
  rcases le_total i j with a|a
  · exact q _ _ a
  simpa only [mul_comm] using q _ _ a

end
end Moment51
#print axioms Moment51.squareSum
#print axioms Moment51.coefficients
#print axioms Moment51.ordered
#print axioms Moment51.generic

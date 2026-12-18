import Check119.Moment51Generic
set_option maxHeartbeats 800000
namespace Moment51
noncomputable section
open Finset Cube122 Tri119 Q122
variable {d : ℕ} {I K : Type} [Fintype I] [Fintype K]

theorem rowCount (d : ℕ) (hd : d=3 ∨ d=4) : Fintype.card (Pairs d) ≤ 3*d-2 := by
  rcases hd with rfl|rfl <;> decide

theorem projected (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : d=3 ∨ d=4) (X Y : P50.Side 4 d) (σ : Fin (3*d-2) → P50.Perm 4)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i) :
    ∀ i j, (∑ a, X a i * X a j) = ∑ a, Y a i * Y a j :=
  generic v alg (by rw [Fintype.card_fin];exact rowCount d hd) X Y σ h

theorem rows (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : d=3 ∨ d=4) (m : Fintype.card I = 3*d-2) (X Y : P50.Side 4 d)
    (σ : I → P50.Perm 4) (z : ∀ i a, ∑ j,P50.diff X Y (σ i) a j*v (i,j)=0) :
    ∀ i j, (∑ a, X a i * X a j) = ∑ a, Y a i * Y a j := by
  refine generic v alg (m.symm ▸ rowCount d hd) X Y σ ?_
  intro i a
  have e := z i a
  simp only [P50.diff,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero] at e
  simpa only [proj,smul_eq_mul,mul_comm] using e

theorem moments (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : d=3 ∨ d=4) (X Y : P50.Side 4 d) (σ : Fin (3*d-2) → P50.Perm 4)
    (z : ∀ i a, ∑ j,P50.diff X Y (σ i) a j*v (i,j)=0) :
    ∀ i j, (∑ a, X a i * X a j) = ∑ a, Y a i * Y a j :=
  rows v alg hd (Fintype.card_fin _) X Y σ z

theorem translated (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : d=3 ∨ d=4) (m : Fintype.card I = 3*d-2) (X Y : P50.Side 4 d)
    (σ : I → P50.Perm 4) (z : ∀ i a, ∑ j,P50.diff X Y (σ i) a j*v (i,j)=0)
    (t : P50.Vec d) :
    ∀ i j, (∑ a, (X a i-t i) * (X a j-t j)) = ∑ a, (Y a i-t i) * (Y a j-t j) := by
  refine rows v alg hd m (fun a => X a-t) (fun a => Y a-t) σ ?_
  intro i a
  simp only [P50.diff,sub_sub_sub_cancel_right]
  exact z i a

end
end Moment51
#print axioms Moment51.rowCount
#print axioms Moment51.projected
#print axioms Moment51.rows
#print axioms Moment51.moments
#print axioms Moment51.translated

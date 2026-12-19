import Check119.CorePotential
namespace CorePot119
open Finset Real
noncomputable section
variable {X J I : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J] [Fintype I]

omit [Nonempty X] in
theorem interchange (f : I → X → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  unfold mean
  rw [sum_comm]
  simp only [div_eq_mul_inv,← sum_mul]

omit [Nonempty X] in
theorem sub (f g : X → ℝ) (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem scaled (a u : ℝ) (Y : J → X → ℝ) :
    mean (pot (a*u) fun j x => a*Y j x) ≤ 2*exp (-(log 2)*(a*u) +
      a*(∑ j, mean (Y j)) + a^2*(∑ j, mean (fun x => Y j x ^ 2))) := by
  apply (expected ..).trans
  simp only [mul_pow,mean_mul,sum_add_distrib,← mul_sum,add_assoc]
  exact le_rfl

theorem kernel_test (Y : J → X → ℝ) {B N R : ℝ} (hr : 0 < R) (nb : 64*B ≤ N)
    (hn : 0 ≤ N) (e : (∑ j, mean (Y j)) ≤ B)
    (sq : (∑ j, mean (fun x => Y j x ^ 2)) ≤ R*B) :
    let a := 1/(4*R)
    mean (pot (a*(N/5)) fun j x => a*Y j x) ≤ 2*exp (-a*N/10) := by
  intro a
  have ha : 0 < a := by unfold a;positivity
  have h : a^2*(R*B) = a*B/4 := by unfold a; field_simp
  apply (scaled ..).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have lg : 2 ≤ 3*log 2 := by linarith [log_two_gt_d9]
  apply le_trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left e ha.le))
    (mul_le_mul_of_nonneg_left sq (sq_nonneg a)))
  rw [h]
  have an : 0 ≤ a*N := by positivity
  have u := mul_le_mul_of_nonneg_right lg an
  have v := mul_le_mul_of_nonneg_left nb ha.le
  linear_combination u/15 + 5*v/256 + 53*an/3840

theorem prefix_test (Y : J → X → ℝ) {L U : ℝ} (hu : 0 < U) (hl : 0 ≤ L)
    (e : (∑ j, mean (Y j)) = 0)
    (sq : (∑ j, mean (fun x => Y j x ^ 2)) ≤ U) :
    let a := L/(4*U)
    mean (pot (a*L) fun j x => a*Y j x) ≤ 2*exp (-L^2/(16*U)) := by
  intro a
  have ha : 0 ≤ a := by unfold a; positivity
  apply (scaled ..).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  rw [e,mul_zero]
  have h : a^2*U = L^2/(16*U) := by unfold a; field_simp;ring
  have w : a*L = L^2/(4*U) := by unfold a; field_simp
  have k : a*L = 4*(a^2*U) := by rw [w,h]; ring
  rw [neg_div]
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left sq (sq_nonneg a)))
  rw [← h]
  have lg : 1 ≤ 2*log 2 := by linarith [log_two_gt_d9]
  have v := mul_le_mul_of_nonneg_right lg (show 0 ≤ a*L by positivity)
  linear_combination v/2 - k/2

theorem select (u : I → ℝ) (Y : I → J → X → ℝ)
    (pen : (J → X) → ℝ) (pos : ∀ z, 0 ≤ pen z)
    (hu : ∀ i, 0 ≤ u i) (h : ∀ i j x, |Y i j x| ≤ 1)
    (risk : (∑ i, mean (pot (u i) (Y i))) + mean pen < 1) :
    ∃ z : J → X, (∀ i, ∑ j, Y i j (z j) < u i) ∧ pen z < 1 := by
  classical
  let F := fun z => (∑ i, pot (u i) (Y i) z) + pen z
  have lt : mean F < 1 := by
    unfold F
    rw [mean_add,interchange]
    exact risk
  obtain ⟨z,hz⟩ : ∃ z, F z < 1 := by
    by_contra! bad
    have a := sub (fun _ => 1) F bad
    rw [constant] at a
    exact lt.not_ge a
  have l : 0 ≤ ∑ i, pot (u i) (Y i) z := sum_nonneg fun _ _ => nonneg .. 
  unfold F at hz
  refine ⟨z,fun i => ?_,by linarith⟩
  by_contra! bad
  have a := detect (hu i) (h i) bad
  exact hz.not_ge ((a.trans (single_le_sum (f:=fun k => pot (u k) (Y k) z)
    (fun _ _ => nonneg ..) (mem_univ i))).trans (le_add_of_nonneg_right (pos z)))
end
end CorePot119
#print axioms CorePot119.interchange
#print axioms CorePot119.sub
#print axioms CorePot119.scaled
#print axioms CorePot119.kernel_test
#print axioms CorePot119.prefix_test
#print axioms CorePot119.select

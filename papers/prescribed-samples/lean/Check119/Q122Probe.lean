import Check119.Q122Matrix
import Mathlib.Tactic.LinearCombination
namespace Q122Latin
set_option maxHeartbeats 5000000

theorem trial0 (z : R → ℝ) (h : ∀ i a,test tab0 probe z i a = 0) : z = 0 := by
  have h0 : (1) * z (0,0) + (-1) * z (0,2) = 0 := by
    have e := h 0 0
    change 1*(z (0,0)-z (0,2)) + 0*(z (0,1)-z (0,3)) = 0 at e
    linear_combination e
  have h1 : (1) * z (1,0) + (-1) * z (1,2) = 0 := by
    have e := h 0 1
    change 1*(z (1,0)-z (1,2)) + 0*(z (1,1)-z (1,3)) = 0 at e
    linear_combination e
  have h2 : (1) * z (2,0) + (-1) * z (2,2) = 0 := by
    have e := h 0 2
    change 1*(z (2,0)-z (2,2)) + 0*(z (2,1)-z (2,3)) = 0 at e
    linear_combination e
  have h3 : (1) * z (3,0) + (-1) * z (3,2) = 0 := by
    have e := h 0 3
    change 1*(z (3,0)-z (3,2)) + 0*(z (3,1)-z (3,3)) = 0 at e
    linear_combination e
  have h4 : (1) * z (0,1) + (-1) * z (1,3) = 0 := by
    have e := h 1 0
    change 0*(z (0,0)-z (1,2)) + 1*(z (0,1)-z (1,3)) = 0 at e
    linear_combination e
  have h5 : (-1) * z (0,3) + (1) * z (1,1) = 0 := by
    have e := h 1 1
    change 0*(z (1,0)-z (0,2)) + 1*(z (1,1)-z (0,3)) = 0 at e
    linear_combination e
  have h6 : (1) * z (2,1) + (-1) * z (3,3) = 0 := by
    have e := h 1 2
    change 0*(z (2,0)-z (3,2)) + 1*(z (2,1)-z (3,3)) = 0 at e
    linear_combination e
  have h7 : (-1) * z (2,3) + (1) * z (3,1) = 0 := by
    have e := h 1 3
    change 0*(z (3,0)-z (2,2)) + 1*(z (3,1)-z (2,3)) = 0 at e
    linear_combination e
  have h8 : (1) * z (0,0) + (1) * z (0,1) + (-1) * z (2,2) + (-1) * z (2,3) = 0 := by
    have e := h 2 0
    change 1*(z (0,0)-z (2,2)) + 1*(z (0,1)-z (2,3)) = 0 at e
    linear_combination e
  have h9 : (1) * z (1,0) + (1) * z (1,1) + (-1) * z (3,2) + (-1) * z (3,3) = 0 := by
    have e := h 2 1
    change 1*(z (1,0)-z (3,2)) + 1*(z (1,1)-z (3,3)) = 0 at e
    linear_combination e
  have h10 : (-1) * z (0,2) + (-1) * z (0,3) + (1) * z (2,0) + (1) * z (2,1) = 0 := by
    have e := h 2 2
    change 1*(z (2,0)-z (0,2)) + 1*(z (2,1)-z (0,3)) = 0 at e
    linear_combination e
  have h11 : (1) * z (0,2) = 0 := by
    have e := h 2 3
    change z (0,2) = 0 at e
    linear_combination e
  have h12 : (1) * z (0,0) + (3) * z (0,1) + (-1) * z (3,2) + (-3) * z (3,3) = 0 := by
    have e := h 3 0
    change 1*(z (0,0)-z (3,2)) + 3*(z (0,1)-z (3,3)) = 0 at e
    linear_combination e
  have h13 : (1) * z (1,0) + (3) * z (1,1) + (-1) * z (2,2) + (-3) * z (2,3) = 0 := by
    have e := h 3 1
    change 1*(z (1,0)-z (2,2)) + 3*(z (1,1)-z (2,3)) = 0 at e
    linear_combination e
  have h14 : (-1) * z (1,2) + (-3) * z (1,3) + (1) * z (2,0) + (3) * z (2,1) = 0 := by
    have e := h 3 2
    change 1*(z (2,0)-z (1,2)) + 3*(z (2,1)-z (1,3)) = 0 at e
    linear_combination e
  have h15 : (1) * z (0,3) = 0 := by
    have e := h 3 3
    change z (0,3) = 0 at e
    linear_combination e
  funext ⟨a,i⟩;fin_cases a <;> fin_cases i <;> simp only [Pi.zero_apply]
  · change z (0,0) = 0; linear_combination (1) * h0 + (1) * h11
  · change z (0,1) = 0; linear_combination (-1/2) * h0 + (1/6) * h1 + (-1/3) * h2 + (1/2) * h4 + (1/2) * h5 + (1/2) * h8 + (1/2) * h10 + (-1/6) * h13 + (-1/6) * h14 + (1) * h15
  · change z (0,2) = 0; linear_combination (1) * h11
  · change z (0,3) = 0; linear_combination (1) * h15
  · change z (1,0) = 0; linear_combination (1/2) * h0 + (1/2) * h1 + (3/2) * h4 + (-1/2) * h5 + (1) * h6 + (1/2) * h9 + (1/2) * h10 + (1) * h11 + (-1/2) * h12 + (-1/2) * h14
  · change z (1,1) = 0; linear_combination (1) * h5 + (1) * h15
  · change z (1,2) = 0; linear_combination (1/2) * h0 + (-1/2) * h1 + (3/2) * h4 + (-1/2) * h5 + (1) * h6 + (1/2) * h9 + (1/2) * h10 + (1) * h11 + (-1/2) * h12 + (-1/2) * h14
  · change z (1,3) = 0; linear_combination (-1/2) * h0 + (1/6) * h1 + (-1/3) * h2 + (-1/2) * h4 + (1/2) * h5 + (1/2) * h8 + (1/2) * h10 + (-1/6) * h13 + (-1/6) * h14 + (1) * h15
  · change z (2,0) = 0; linear_combination (1/2) * h0 + (1/2) * h2 + (-1/2) * h5 + (-1/2) * h6 + (-3/4) * h8 + (-1/4) * h9 + (1/2) * h10 + (1) * h11 + (1/4) * h12 + (1/4) * h13
  · change z (2,1) = 0; linear_combination (-1/2) * h0 + (-1/2) * h2 + (1/2) * h5 + (1/2) * h6 + (3/4) * h8 + (1/4) * h9 + (1/2) * h10 + (-1/4) * h12 + (-1/4) * h13 + (1) * h15
  · change z (2,2) = 0; linear_combination (1/2) * h0 + (-1/2) * h2 + (-1/2) * h5 + (-1/2) * h6 + (-3/4) * h8 + (-1/4) * h9 + (1/2) * h10 + (1) * h11 + (1/4) * h12 + (1/4) * h13
  · change z (2,3) = 0; linear_combination (1/6) * h1 + (1/6) * h2 + (1/2) * h4 + (1) * h5 + (1/2) * h6 + (1/4) * h8 + (1/4) * h9 + (-1/4) * h12 + (-5/12) * h13 + (-1/6) * h14 + (1) * h15
  · change z (3,0) = 0; linear_combination (1) * h0 + (1/2) * h1 + (1/2) * h2 + (1) * h3 + (3/2) * h4 + (3/2) * h6 + (-3/4) * h8 + (-3/4) * h9 + (1) * h11 + (-1/4) * h12 + (1/4) * h13 + (-1/2) * h14
  · change z (3,1) = 0; linear_combination (1/6) * h1 + (1/6) * h2 + (1/2) * h4 + (1) * h5 + (1/2) * h6 + (1) * h7 + (1/4) * h8 + (1/4) * h9 + (-1/4) * h12 + (-5/12) * h13 + (-1/6) * h14 + (1) * h15
  · change z (3,2) = 0; linear_combination (1) * h0 + (1/2) * h1 + (1/2) * h2 + (3/2) * h4 + (3/2) * h6 + (-3/4) * h8 + (-3/4) * h9 + (1) * h11 + (-1/4) * h12 + (1/4) * h13 + (-1/2) * h14
  · change z (3,3) = 0; linear_combination (-1/2) * h0 + (-1/2) * h2 + (1/2) * h5 + (-1/2) * h6 + (3/4) * h8 + (1/4) * h9 + (1/2) * h10 + (-1/4) * h12 + (-1/4) * h13 + (1) * h15
theorem trial1 (z : R → ℝ) (h : ∀ i a,test tab1 probe z i a = 0) : z = 0 := by
  have h0 : (1) * z (0,0) + (-1) * z (0,2) = 0 := by
    have e := h 0 0
    change 1*(z (0,0)-z (0,2)) + 0*(z (0,1)-z (0,3)) = 0 at e
    linear_combination e
  have h1 : (1) * z (1,0) + (-1) * z (1,2) = 0 := by
    have e := h 0 1
    change 1*(z (1,0)-z (1,2)) + 0*(z (1,1)-z (1,3)) = 0 at e
    linear_combination e
  have h2 : (1) * z (2,0) + (-1) * z (2,2) = 0 := by
    have e := h 0 2
    change 1*(z (2,0)-z (2,2)) + 0*(z (2,1)-z (2,3)) = 0 at e
    linear_combination e
  have h3 : (1) * z (3,0) + (-1) * z (3,2) = 0 := by
    have e := h 0 3
    change 1*(z (3,0)-z (3,2)) + 0*(z (3,1)-z (3,3)) = 0 at e
    linear_combination e
  have h4 : (1) * z (0,1) + (-1) * z (1,3) = 0 := by
    have e := h 1 0
    change 0*(z (0,0)-z (1,2)) + 1*(z (0,1)-z (1,3)) = 0 at e
    linear_combination e
  have h5 : (-1) * z (0,3) + (1) * z (1,1) = 0 := by
    have e := h 1 1
    change 0*(z (1,0)-z (0,2)) + 1*(z (1,1)-z (0,3)) = 0 at e
    linear_combination e
  have h6 : (1) * z (2,1) + (-1) * z (3,3) = 0 := by
    have e := h 1 2
    change 0*(z (2,0)-z (3,2)) + 1*(z (2,1)-z (3,3)) = 0 at e
    linear_combination e
  have h7 : (-1) * z (2,3) + (1) * z (3,1) = 0 := by
    have e := h 1 3
    change 0*(z (3,0)-z (2,2)) + 1*(z (3,1)-z (2,3)) = 0 at e
    linear_combination e
  have h8 : (1) * z (0,0) + (1) * z (0,1) + (-1) * z (2,2) + (-1) * z (2,3) = 0 := by
    have e := h 2 0
    change 1*(z (0,0)-z (2,2)) + 1*(z (0,1)-z (2,3)) = 0 at e
    linear_combination e
  have h9 : (1) * z (1,0) + (1) * z (1,1) + (-1) * z (3,2) + (-1) * z (3,3) = 0 := by
    have e := h 2 1
    change 1*(z (1,0)-z (3,2)) + 1*(z (1,1)-z (3,3)) = 0 at e
    linear_combination e
  have h10 : (-1) * z (1,2) + (-1) * z (1,3) + (1) * z (2,0) + (1) * z (2,1) = 0 := by
    have e := h 2 2
    change 1*(z (2,0)-z (1,2)) + 1*(z (2,1)-z (1,3)) = 0 at e
    linear_combination e
  have h11 : (1) * z (0,2) = 0 := by
    have e := h 2 3
    change z (0,2) = 0 at e
    linear_combination e
  have h12 : (1) * z (0,0) + (3) * z (0,1) + (-1) * z (3,2) + (-3) * z (3,3) = 0 := by
    have e := h 3 0
    change 1*(z (0,0)-z (3,2)) + 3*(z (0,1)-z (3,3)) = 0 at e
    linear_combination e
  have h13 : (1) * z (1,0) + (3) * z (1,1) + (-1) * z (2,2) + (-3) * z (2,3) = 0 := by
    have e := h 3 1
    change 1*(z (1,0)-z (2,2)) + 3*(z (1,1)-z (2,3)) = 0 at e
    linear_combination e
  have h14 : (-1) * z (0,2) + (-3) * z (0,3) + (1) * z (2,0) + (3) * z (2,1) = 0 := by
    have e := h 3 2
    change 1*(z (2,0)-z (0,2)) + 3*(z (2,1)-z (0,3)) = 0 at e
    linear_combination e
  have h15 : (1) * z (0,3) = 0 := by
    have e := h 3 3
    change z (0,3) = 0 at e
    linear_combination e
  funext ⟨a,i⟩;fin_cases a <;> fin_cases i <;> simp only [Pi.zero_apply]
  · change z (0,0) = 0; linear_combination (1) * h0 + (1) * h11
  · change z (0,1) = 0; linear_combination (-1/4) * h0 + (1/4) * h1 + (1/4) * h4 + (1/4) * h5 + (-1/2) * h6 + (-1/4) * h9 + (-1/4) * h10 + (1/4) * h12 + (1/4) * h14 + (1) * h15
  · change z (0,2) = 0; linear_combination (1) * h11
  · change z (0,3) = 0; linear_combination (1) * h15
  · change z (1,0) = 0; linear_combination (3/4) * h0 + (3/4) * h1 + (1/2) * h2 + (3/4) * h4 + (-3/4) * h5 + (-3/4) * h8 + (-3/4) * h10 + (1) * h11 + (1/4) * h13 + (1/4) * h14
  · change z (1,1) = 0; linear_combination (1) * h5 + (1) * h15
  · change z (1,2) = 0; linear_combination (3/4) * h0 + (-1/4) * h1 + (1/2) * h2 + (3/4) * h4 + (-3/4) * h5 + (-3/4) * h8 + (-3/4) * h10 + (1) * h11 + (1/4) * h13 + (1/4) * h14
  · change z (1,3) = 0; linear_combination (-1/4) * h0 + (1/4) * h1 + (-3/4) * h4 + (1/4) * h5 + (-1/2) * h6 + (-1/4) * h9 + (-1/4) * h10 + (1/4) * h12 + (1/4) * h14 + (1) * h15
  · change z (2,0) = 0; linear_combination (3/4) * h0 + (3/4) * h2 + (-3/4) * h5 + (-3/4) * h6 + (-9/8) * h8 + (-3/8) * h9 + (1) * h11 + (3/8) * h12 + (3/8) * h13 + (1/4) * h14
  · change z (2,1) = 0; linear_combination (-1/4) * h0 + (-1/4) * h2 + (1/4) * h5 + (1/4) * h6 + (3/8) * h8 + (1/8) * h9 + (-1/8) * h12 + (-1/8) * h13 + (1/4) * h14 + (1) * h15
  · change z (2,2) = 0; linear_combination (3/4) * h0 + (-1/4) * h2 + (-3/4) * h5 + (-3/4) * h6 + (-9/8) * h8 + (-3/8) * h9 + (1) * h11 + (3/8) * h12 + (3/8) * h13 + (1/4) * h14
  · change z (2,3) = 0; linear_combination (1/4) * h1 + (1/4) * h2 + (1/4) * h4 + (1) * h5 + (1/4) * h6 + (1/8) * h8 + (1/8) * h9 + (-1/4) * h10 + (-1/8) * h12 + (-3/8) * h13 + (1) * h15
  · change z (3,0) = 0; linear_combination (1) * h0 + (3/4) * h1 + (3/4) * h2 + (1) * h3 + (3/4) * h4 + (3/4) * h6 + (-9/8) * h8 + (-9/8) * h9 + (-3/4) * h10 + (1) * h11 + (1/8) * h12 + (3/8) * h13
  · change z (3,1) = 0; linear_combination (1/4) * h1 + (1/4) * h2 + (1/4) * h4 + (1) * h5 + (1/4) * h6 + (1) * h7 + (1/8) * h8 + (1/8) * h9 + (-1/4) * h10 + (-1/8) * h12 + (-3/8) * h13 + (1) * h15
  · change z (3,2) = 0; linear_combination (1) * h0 + (3/4) * h1 + (3/4) * h2 + (3/4) * h4 + (3/4) * h6 + (-9/8) * h8 + (-9/8) * h9 + (-3/4) * h10 + (1) * h11 + (1/8) * h12 + (3/8) * h13
  · change z (3,3) = 0; linear_combination (-1/4) * h0 + (-1/4) * h2 + (1/4) * h5 + (-3/4) * h6 + (3/8) * h8 + (1/8) * h9 + (-1/8) * h12 + (-1/8) * h13 + (1/4) * h14 + (1) * h15
theorem trial2 (z : R → ℝ) (h : ∀ i a,test tab2 probe z i a = 0) : z = 0 := by
  have h0 : (1) * z (0,0) + (-1) * z (0,2) = 0 := by
    have e := h 0 0
    change 1*(z (0,0)-z (0,2)) + 0*(z (0,1)-z (0,3)) = 0 at e
    linear_combination e
  have h1 : (1) * z (1,0) + (-1) * z (1,2) = 0 := by
    have e := h 0 1
    change 1*(z (1,0)-z (1,2)) + 0*(z (1,1)-z (1,3)) = 0 at e
    linear_combination e
  have h2 : (1) * z (2,0) + (-1) * z (2,2) = 0 := by
    have e := h 0 2
    change 1*(z (2,0)-z (2,2)) + 0*(z (2,1)-z (2,3)) = 0 at e
    linear_combination e
  have h3 : (1) * z (3,0) + (-1) * z (3,2) = 0 := by
    have e := h 0 3
    change 1*(z (3,0)-z (3,2)) + 0*(z (3,1)-z (3,3)) = 0 at e
    linear_combination e
  have h4 : (1) * z (0,1) + (-1) * z (1,3) = 0 := by
    have e := h 1 0
    change 0*(z (0,0)-z (1,2)) + 1*(z (0,1)-z (1,3)) = 0 at e
    linear_combination e
  have h5 : (1) * z (1,1) + (-1) * z (2,3) = 0 := by
    have e := h 1 1
    change 0*(z (1,0)-z (2,2)) + 1*(z (1,1)-z (2,3)) = 0 at e
    linear_combination e
  have h6 : (1) * z (2,1) + (-1) * z (3,3) = 0 := by
    have e := h 1 2
    change 0*(z (2,0)-z (3,2)) + 1*(z (2,1)-z (3,3)) = 0 at e
    linear_combination e
  have h7 : (-1) * z (0,3) + (1) * z (3,1) = 0 := by
    have e := h 1 3
    change 0*(z (3,0)-z (0,2)) + 1*(z (3,1)-z (0,3)) = 0 at e
    linear_combination e
  have h8 : (1) * z (0,0) + (1) * z (0,1) + (-1) * z (2,2) + (-1) * z (2,3) = 0 := by
    have e := h 2 0
    change 1*(z (0,0)-z (2,2)) + 1*(z (0,1)-z (2,3)) = 0 at e
    linear_combination e
  have h9 : (1) * z (1,0) + (1) * z (1,1) + (-1) * z (3,2) + (-1) * z (3,3) = 0 := by
    have e := h 2 1
    change 1*(z (1,0)-z (3,2)) + 1*(z (1,1)-z (3,3)) = 0 at e
    linear_combination e
  have h10 : (-1) * z (0,2) + (-1) * z (0,3) + (1) * z (2,0) + (1) * z (2,1) = 0 := by
    have e := h 2 2
    change 1*(z (2,0)-z (0,2)) + 1*(z (2,1)-z (0,3)) = 0 at e
    linear_combination e
  have h11 : (1) * z (0,2) = 0 := by
    have e := h 2 3
    change z (0,2) = 0 at e
    linear_combination e
  have h12 : (1) * z (0,0) + (3) * z (0,1) + (-1) * z (3,2) + (-3) * z (3,3) = 0 := by
    have e := h 3 0
    change 1*(z (0,0)-z (3,2)) + 3*(z (0,1)-z (3,3)) = 0 at e
    linear_combination e
  have h13 : (-1) * z (0,2) + (-3) * z (0,3) + (1) * z (1,0) + (3) * z (1,1) = 0 := by
    have e := h 3 1
    change 1*(z (1,0)-z (0,2)) + 3*(z (1,1)-z (0,3)) = 0 at e
    linear_combination e
  have h14 : (-1) * z (1,2) + (-3) * z (1,3) + (1) * z (2,0) + (3) * z (2,1) = 0 := by
    have e := h 3 2
    change 1*(z (2,0)-z (1,2)) + 3*(z (2,1)-z (1,3)) = 0 at e
    linear_combination e
  have h15 : (1) * z (0,3) = 0 := by
    have e := h 3 3
    change z (0,3) = 0 at e
    linear_combination e
  funext ⟨a,i⟩;fin_cases a <;> fin_cases i <;> simp only [Pi.zero_apply]
  · change z (0,0) = 0; linear_combination (1) * h0 + (1) * h11
  · change z (0,1) = 0; linear_combination (-3/5) * h0 + (-2/5) * h2 + (-2/5) * h5 + (-2/5) * h6 + (2/5) * h8 + (-1/5) * h9 + (2/5) * h10 + (1/5) * h12 + (1/5) * h13 + (1) * h15
  · change z (0,2) = 0; linear_combination (1) * h11
  · change z (0,3) = 0; linear_combination (1) * h15
  · change z (1,0) = 0; linear_combination (3/5) * h0 + (3/5) * h1 + (9/5) * h4 + (6/5) * h6 + (3/5) * h9 + (3/5) * h10 + (1) * h11 + (-3/5) * h12 + (-1/5) * h13 + (-3/5) * h14
  · change z (1,1) = 0; linear_combination (-1/5) * h0 + (-1/5) * h1 + (-3/5) * h4 + (-2/5) * h6 + (-1/5) * h9 + (-1/5) * h10 + (1/5) * h12 + (2/5) * h13 + (1/5) * h14 + (1) * h15
  · change z (1,2) = 0; linear_combination (3/5) * h0 + (-2/5) * h1 + (9/5) * h4 + (6/5) * h6 + (3/5) * h9 + (3/5) * h10 + (1) * h11 + (-3/5) * h12 + (-1/5) * h13 + (-3/5) * h14
  · change z (1,3) = 0; linear_combination (-3/5) * h0 + (-2/5) * h2 + (-1) * h4 + (-2/5) * h5 + (-2/5) * h6 + (2/5) * h8 + (-1/5) * h9 + (2/5) * h10 + (1/5) * h12 + (1/5) * h13 + (1) * h15
  · change z (2,0) = 0; linear_combination (3/5) * h0 + (1/5) * h1 + (3/5) * h2 + (3/5) * h4 + (3/5) * h5 + (-3/5) * h8 + (3/5) * h10 + (1) * h11 + (-1/5) * h13 + (-1/5) * h14
  · change z (2,1) = 0; linear_combination (-3/5) * h0 + (-1/5) * h1 + (-3/5) * h2 + (-3/5) * h4 + (-3/5) * h5 + (3/5) * h8 + (2/5) * h10 + (1/5) * h13 + (1/5) * h14 + (1) * h15
  · change z (2,2) = 0; linear_combination (3/5) * h0 + (1/5) * h1 + (-2/5) * h2 + (3/5) * h4 + (3/5) * h5 + (-3/5) * h8 + (3/5) * h10 + (1) * h11 + (-1/5) * h13 + (-1/5) * h14
  · change z (2,3) = 0; linear_combination (-1/5) * h0 + (-1/5) * h1 + (-3/5) * h4 + (-1) * h5 + (-2/5) * h6 + (-1/5) * h9 + (-1/5) * h10 + (1/5) * h12 + (2/5) * h13 + (1/5) * h14 + (1) * h15
  · change z (3,0) = 0; linear_combination (1) * h0 + (3/5) * h1 + (3/5) * h2 + (1) * h3 + (9/5) * h4 + (3/5) * h5 + (9/5) * h6 + (-3/5) * h8 + (-3/5) * h9 + (1) * h11 + (-2/5) * h12 + (-3/5) * h14
  · change z (3,1) = 0; linear_combination (1) * h7 + (1) * h15
  · change z (3,2) = 0; linear_combination (1) * h0 + (3/5) * h1 + (3/5) * h2 + (9/5) * h4 + (3/5) * h5 + (9/5) * h6 + (-3/5) * h8 + (-3/5) * h9 + (1) * h11 + (-2/5) * h12 + (-3/5) * h14
  · change z (3,3) = 0; linear_combination (-3/5) * h0 + (-1/5) * h1 + (-3/5) * h2 + (-3/5) * h4 + (-3/5) * h5 + (-1) * h6 + (3/5) * h8 + (2/5) * h10 + (1/5) * h13 + (1/5) * h14 + (1) * h15
theorem trial3 (z : R → ℝ) (h : ∀ i a,test tab3 probe z i a = 0) : z = 0 := by
  have h0 : (1) * z (0,0) + (-1) * z (0,2) = 0 := by
    have e := h 0 0
    change 1*(z (0,0)-z (0,2)) + 0*(z (0,1)-z (0,3)) = 0 at e
    linear_combination e
  have h1 : (1) * z (1,0) + (-1) * z (1,2) = 0 := by
    have e := h 0 1
    change 1*(z (1,0)-z (1,2)) + 0*(z (1,1)-z (1,3)) = 0 at e
    linear_combination e
  have h2 : (1) * z (2,0) + (-1) * z (2,2) = 0 := by
    have e := h 0 2
    change 1*(z (2,0)-z (2,2)) + 0*(z (2,1)-z (2,3)) = 0 at e
    linear_combination e
  have h3 : (1) * z (3,0) + (-1) * z (3,2) = 0 := by
    have e := h 0 3
    change 1*(z (3,0)-z (3,2)) + 0*(z (3,1)-z (3,3)) = 0 at e
    linear_combination e
  have h4 : (1) * z (0,1) + (-1) * z (1,3) = 0 := by
    have e := h 1 0
    change 0*(z (0,0)-z (1,2)) + 1*(z (0,1)-z (1,3)) = 0 at e
    linear_combination e
  have h5 : (1) * z (1,1) + (-1) * z (3,3) = 0 := by
    have e := h 1 1
    change 0*(z (1,0)-z (3,2)) + 1*(z (1,1)-z (3,3)) = 0 at e
    linear_combination e
  have h6 : (-1) * z (0,3) + (1) * z (2,1) = 0 := by
    have e := h 1 2
    change 0*(z (2,0)-z (0,2)) + 1*(z (2,1)-z (0,3)) = 0 at e
    linear_combination e
  have h7 : (-1) * z (2,3) + (1) * z (3,1) = 0 := by
    have e := h 1 3
    change 0*(z (3,0)-z (2,2)) + 1*(z (3,1)-z (2,3)) = 0 at e
    linear_combination e
  have h8 : (1) * z (0,0) + (1) * z (0,1) + (-1) * z (2,2) + (-1) * z (2,3) = 0 := by
    have e := h 2 0
    change 1*(z (0,0)-z (2,2)) + 1*(z (0,1)-z (2,3)) = 0 at e
    linear_combination e
  have h9 : (-1) * z (0,2) + (-1) * z (0,3) + (1) * z (1,0) + (1) * z (1,1) = 0 := by
    have e := h 2 1
    change 1*(z (1,0)-z (0,2)) + 1*(z (1,1)-z (0,3)) = 0 at e
    linear_combination e
  have h10 : (1) * z (2,0) + (1) * z (2,1) + (-1) * z (3,2) + (-1) * z (3,3) = 0 := by
    have e := h 2 2
    change 1*(z (2,0)-z (3,2)) + 1*(z (2,1)-z (3,3)) = 0 at e
    linear_combination e
  have h11 : (1) * z (0,2) = 0 := by
    have e := h 2 3
    change z (0,2) = 0 at e
    linear_combination e
  have h12 : (1) * z (0,0) + (3) * z (0,1) + (-1) * z (3,2) + (-3) * z (3,3) = 0 := by
    have e := h 3 0
    change 1*(z (0,0)-z (3,2)) + 3*(z (0,1)-z (3,3)) = 0 at e
    linear_combination e
  have h13 : (1) * z (1,0) + (3) * z (1,1) + (-1) * z (2,2) + (-3) * z (2,3) = 0 := by
    have e := h 3 1
    change 1*(z (1,0)-z (2,2)) + 3*(z (1,1)-z (2,3)) = 0 at e
    linear_combination e
  have h14 : (-1) * z (1,2) + (-3) * z (1,3) + (1) * z (2,0) + (3) * z (2,1) = 0 := by
    have e := h 3 2
    change 1*(z (2,0)-z (1,2)) + 3*(z (2,1)-z (1,3)) = 0 at e
    linear_combination e
  have h15 : (1) * z (0,3) = 0 := by
    have e := h 3 3
    change z (0,3) = 0 at e
    linear_combination e
  funext ⟨a,i⟩;fin_cases a <;> fin_cases i <;> simp only [Pi.zero_apply]
  · change z (0,0) = 0; linear_combination (1) * h0 + (1) * h11
  · change z (0,1) = 0; linear_combination (1) * h0 + (2/3) * h1 + (2/3) * h2 + (2) * h4 + (2) * h6 + (-1) * h8 + (-1) * h9 + (1/3) * h13 + (-2/3) * h14 + (1) * h15
  · change z (0,2) = 0; linear_combination (1) * h11
  · change z (0,3) = 0; linear_combination (1) * h15
  · change z (1,0) = 0; linear_combination (-1) * h0 + (-1) * h1 + (-3) * h4 + (-2) * h5 + (-2) * h6 + (2) * h9 + (-1) * h10 + (1) * h11 + (1) * h12 + (1) * h14
  · change z (1,1) = 0; linear_combination (1) * h0 + (1) * h1 + (3) * h4 + (2) * h5 + (2) * h6 + (-1) * h9 + (1) * h10 + (-1) * h12 + (-1) * h14 + (1) * h15
  · change z (1,2) = 0; linear_combination (-1) * h0 + (-2) * h1 + (-3) * h4 + (-2) * h5 + (-2) * h6 + (2) * h9 + (-1) * h10 + (1) * h11 + (1) * h12 + (1) * h14
  · change z (1,3) = 0; linear_combination (1) * h0 + (2/3) * h1 + (2/3) * h2 + (1) * h4 + (2) * h6 + (-1) * h8 + (-1) * h9 + (1/3) * h13 + (-2/3) * h14 + (1) * h15
  · change z (2,0) = 0; linear_combination (2) * h0 + (2) * h2 + (-2) * h5 + (1) * h6 + (-3) * h8 + (-1) * h9 + (-1) * h10 + (1) * h11 + (1) * h12 + (1) * h13
  · change z (2,1) = 0; linear_combination (1) * h6 + (1) * h15
  · change z (2,2) = 0; linear_combination (2) * h0 + (1) * h2 + (-2) * h5 + (1) * h6 + (-3) * h8 + (-1) * h9 + (-1) * h10 + (1) * h11 + (1) * h12 + (1) * h13
  · change z (2,3) = 0; linear_combination (2/3) * h1 + (-1/3) * h2 + (2) * h4 + (2) * h5 + (1) * h6 + (1) * h8 + (1) * h10 + (-1) * h12 + (-2/3) * h13 + (-2/3) * h14 + (1) * h15
  · change z (3,0) = 0; linear_combination (1) * h0 + (-1) * h1 + (2) * h2 + (1) * h3 + (-3) * h4 + (-3) * h5 + (-3) * h8 + (-3) * h10 + (1) * h11 + (2) * h12 + (1) * h13 + (1) * h14
  · change z (3,1) = 0; linear_combination (2/3) * h1 + (-1/3) * h2 + (2) * h4 + (2) * h5 + (1) * h6 + (1) * h7 + (1) * h8 + (1) * h10 + (-1) * h12 + (-2/3) * h13 + (-2/3) * h14 + (1) * h15
  · change z (3,2) = 0; linear_combination (1) * h0 + (-1) * h1 + (2) * h2 + (-3) * h4 + (-3) * h5 + (-3) * h8 + (-3) * h10 + (1) * h11 + (2) * h12 + (1) * h13 + (1) * h14
  · change z (3,3) = 0; linear_combination (1) * h0 + (1) * h1 + (3) * h4 + (1) * h5 + (2) * h6 + (-1) * h9 + (1) * h10 + (-1) * h12 + (-1) * h14 + (1) * h15
end Q122Latin
#print axioms Q122Latin.trial3

import Check119.Ent50Match
namespace Ent50
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]

theorem keep (t : I → ℝ) {d C L B : ℝ} (hb : 0 < B)
    (hm : (d+C)*(L-1/(B+1)) < Fintype.card I)
    (one : ∀ i,1 ≤ t i) (sum : ∑ i,t i ≤ (d+C)*L) :
    (d+C)*(L-1) < ((univ.filter fun i => t i < 1+1/B).card : ℝ) := by
  have p (i) : B+1-B*t i ≤ if t i < 1+1/B then (1:ℝ) else 0 := by
    split
    · linarith only [mul_le_mul_of_nonneg_left (one i) hb.le]
    · rename_i h
      have a := mul_le_mul_of_nonneg_left (le_of_not_gt h) hb.le
      rw [mul_add,mul_div_cancel₀ _ hb.ne'] at a
      linarith only [a]
  have a := sum_le_sum (s:=univ) fun i _ => p i
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_boole] at a
  apply lt_of_lt_of_le _ a
  have b := mul_lt_mul_of_pos_right hm (by positivity : 0 < B+1)
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)] at b
  linarith only [b,mul_le_mul_of_nonneg_left sum hb.le]

theorem log_loss {N s : ℝ} (hN : 4 ≤ N) (hs : 2 ≤ s) (gap : s ≤ N-2) :
    Real.logb 2 s ≤ Real.logb 2 N-2/N := by
  have n : 0 < N := by linarith
  have t : 0 < s := by linarith
  have a := Real.log_le_sub_one_of_pos (div_pos t n)
  rw [Real.log_div t.ne' n.ne'] at a
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have c : s/N-1 ≤ -(2/N) := by
    field_simp
    linarith
  have u : Real.log 2 ≤ 1 := by linarith only [b]
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ 2/N by positivity)
  rw [Real.logb,Real.logb,le_sub_iff_add_le]
  have h := show 0 < Real.log 2 from Real.log_pos (by norm_num)
  rw [le_div_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
  linarith only [a,c,v]

theorem penalty {N : ℝ} (hN : 4 ≤ N) :
    1/(N*(N-2)+1) < 1/(N*(N-2)) ∧ 1/(N*(N-2)) ≤ 1/N ∧ 1/N < 2/N := by
  have nv : 0 < N := by linarith
  have t : N ≤ N*(N-2) := by nlinarith
  have z := nv.trans_le t
  exact ⟨one_div_lt_one_div_of_lt z (by linarith),one_div_le_one_div_of_le nv t,
    div_lt_div_of_pos_right (by norm_num) nv⟩

end
end Ent50
#print axioms Ent50.keep
#print axioms Ent50.log_loss
#print axioms Ent50.penalty

import Check119.Cyclic122Space
noncomputable section
namespace Cyclic122
open Polynomial Module M122Jac M122Pre Finset
open scoped Classical
variable {a v w : Six Pol} {F : Finset ℝ} {σ : Matching}
theorem nodeprod_dvd {p : Pol} (e : ∀ x ∈ F,eval x p = 0) : nodeprod F ∣ p := by
  induction F using Finset.induction_on generalizing p with
  | empty => simp [nodeprod]
  | @insert x F h ih =>
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (e x (mem_insert_self ..))
    have z (y) (hy : y ∈ F) : eval y q=0 := by
      have g := e y (mem_insert_of_mem hy)
      rw [eval_mul,eval_sub,eval_X,eval_C] at g
      exact (mul_eq_zero.mp g).resolve_left
        (sub_ne_zero.mpr (fun t => h (t ▸ hy)))
    rw [show nodeprod (insert x F) = (X-C x)*nodeprod F by simp [nodeprod,h]]
    exact mul_dvd_mul_left _ (ih z)

theorem vanish_fixed (h : v ∈ tangent a F σ) {x : ℝ} (g : x ∈ F) :
    eval x (gram v v) = 0 ∧ eval x (cubic v) = 0 := by
  have eq (i) : eval x (signed (front v) i) = eval x (signed (back v) (σ x i)) := by
    have e := h.2.2 _ g i
    rwa [row,eval_sub,sub_eq_zero] at e
  have powers (k : ℕ) : eval x (∑ i,signed (front v) i ^ k) =
      eval x (∑ i,signed (back v) i ^ k) := by
    simp only [eval_finset_sum,eval_pow,eq]
    exact Equiv.sum_comp (σ x) (fun i => (signed (back v) i).eval x ^ k)
  have s := powers 2
  have u := powers 3
  rw [moment2,moment2,eval_mul,eval_mul,eval_ofNat] at s
  rw [moment3,moment3,eval_mul,eval_mul,eval_ofNat] at u
  have e : pack6 (front v) (back v)=v := by funext i;fin_cases i <;> rfl
  rw [←e,gram_pack,cubic_pack,eval_sub,eval_sub,sub_eq_zero,sub_eq_zero]
  exact ⟨mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) s,
    mul_left_cancel₀ (by norm_num : (24:ℝ) ≠ 0) u⟩

theorem gram_dvd (h : v ∈ tangent a F σ) (k : w ∈ tangent a F σ) :
    nodeprod F ∣ gram v w := by
  apply nodeprod_dvd
  intro x hx
  have t := (vanish_fixed ((tangent a F σ).add_mem h k) hx).1
  rw [add_r,add_l,add_l,sym w v,eval_add,eval_add,eval_add,(vanish_fixed h hx).1,(vanish_fixed k hx).1] at t
  linarith

theorem cubic_dvd (h : v ∈ tangent a F σ) : nodeprod F ∣ cubic v :=
  nodeprod_dvd fun _ hx => (vanish_fixed h hx).2

theorem twice {p Δ q : Pol} (p0 : p ≠ 0) (n : Δ ≠ 0)
    (z : ∀ x ∈ F,eval x Δ=0) (e : Δ*p= -(q^2)) : 2*F.card ≤ Δ.natDegree + p.natDegree := by
  have w : q ≠ 0 := by rintro rfl; exact (mul_ne_zero n p0) (by simpa using e)
  have t : F.card ≤ q.natDegree := by
    apply roots_bound w
    intro x h
    have a := congrArg (eval x) e
    simpa [z _ h] using a.symm
  have a := congrArg natDegree e
  rw [natDegree_mul n p0,natDegree_neg,natDegree_pow] at a
  omega
end Cyclic122
#print axioms Cyclic122.nodeprod_dvd
#print axioms Cyclic122.gram_dvd
#print axioms Cyclic122.cubic_dvd
#print axioms Cyclic122.twice

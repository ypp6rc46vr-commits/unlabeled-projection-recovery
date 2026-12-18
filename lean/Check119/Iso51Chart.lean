import Check119.Iso51Base
import Check119.P51Cost
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Iso51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B D M : Sub} {E : FieldQ} {t k : ℕ}
open MvPolynomial
variable {J : Type} [Fintype J]

def free (b : Basis J ℝ A) (i : J) (x : A) (j : {j : J // j ≠ i}) :=
  b.repr x j.val / b.repr x i

theorem evaluate (b : Basis J ℝ A) (i : J) (mem : ∀ j,(b j).val ∈ R E) :
    ∃ p : MvPolynomial {j : J // j ≠ i} E, ∀ x : A,b.repr x i ≠ 0 →
      aeval (free b i x) p = form x.val x.val / (b.repr x i)^2 := by
  classical
  let coeff (j : J) : MvPolynomial {j : J // j ≠ i} E :=
    if h : j=i then 1 else X ⟨j,h⟩
  let lin (f : Dom →ₗ[ℝ] ℝ) (ok : ∀ j, f (b j).val ∈ E) :=
    ∑ j, coeff j * C (⟨_,ok j⟩ : E)
  let l (j : Fin 5) : Dom →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (LinearMap.fst ℝ _ _)
  let r (j : Fin 5) : Dom →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (LinearMap.snd ℝ _ _)
  refine ⟨(∑ j, lin (l j) (fun u => (mem u j).1)^2) -
    ∑ j,lin (r j) (fun u => (mem u j).2)^2,fun x hx => ?_⟩
  have ce (j) : aeval (free b i x) (coeff j) = b.repr x j / b.repr x i := by
    by_cases h : j=i
    · simp [coeff,h,div_self hx]
    simp [coeff,h,free]
  have ev (f : Dom →ₗ[ℝ] ℝ) (ok : ∀ j,f (b j).val ∈ E) :
      aeval (free b i x) (lin f ok) = f x.val / b.repr x i := by
    have eq := congrArg (f.comp A.subtype) (b.sum_repr x)
    rw [map_sum] at eq
    simp only [map_smul,smul_eq_mul] at eq
    simp only [lin,map_sum,map_mul,ce,aeval_C,div_mul_eq_mul_div,←Finset.sum_div]
    exact congrArg (fun t => t / b.repr x i) eq
  simp only [map_sum,map_sub,map_pow,ev,form,sub_div,div_pow,←Finset.sum_div,←pow_two]
  rfl

theorem chart (b : Basis J ℝ A) (i : J) (mem : ∀ j,(b j).val ∈ R E)
    (nonzero : ∃ y : A, form y.val y.val ≠ 0)
    (x : A) (hx : b.repr x i ≠ 0) (zero : form x.val x.val = 0) :
    ¬AlgebraicIndependent E (free b i x) := by
  intro alg
  obtain ⟨p,ev⟩ := evaluate b i mem
  have z : p=0 := alg (by rw [ev x hx,zero,zero_div,map_zero])
  have vanish (y : A) (hy : b.repr y i ≠ 0) : form y.val y.val=0 := by
    have q := ev y hy
    rw [z,map_zero] at q
    exact (div_eq_zero_iff.mp q.symm).resolve_right (pow_ne_zero _ hy)
  obtain ⟨y,nz⟩ := nonzero
  by_cases h : b.repr y i=0
  · have plus := vanish (y+x) (by simp [h,hx])
    have more := vanish (y+(x+x)) (by simp [h,←two_mul,hx])
    simp only [Submodule.coe_add,form_add_left,form_add_right] at plus more
    exact nz (by linarith)
  exact nz (vanish y h)

end
end Iso51
#print axioms Iso51.evaluate
#print axioms Iso51.chart

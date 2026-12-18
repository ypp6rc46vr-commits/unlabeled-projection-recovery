import Mathlib.Data.Finsupp.Encodable
import Check119.Q122ParamField
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Polynomial.Roots
namespace Q122
open MeasureTheory Set Filter
open scoped Pointwise
variable {I : Type}

theorem along (p : MvPolynomial I ℝ) (x y : I → ℝ) :
    ∃ q : Polynomial ℝ, ∀ t : ℝ,
      q.eval t = MvPolynomial.eval ((1-t) • y + t • x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨Polynomial.C r,fun _ => by simp⟩
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    exact ⟨a+b,fun t => by rw [Polynomial.eval_add,ha,hb,map_add]⟩
  | mul_X p i ih =>
    obtain ⟨a,ha⟩ := ih
    open Polynomial in
      refine ⟨a*((1-X)*C (y i) + X*C (x i)),fun t => ?_⟩
    simp [ha]
    exact Or.inl (mul_comm _ _)

variable [Fintype I]

theorem affine_ae (p : (I → ℝ) → Prop) (x : I → ℝ) {t : ℝ} (ht : t ≠ 1)
    (h : ∀ᵐ y ∂volume, p ((1-t) • y + t • x)) : ∀ᵐ v ∂volume, p v := by
  let s := {y : I → ℝ | ¬ p ((1-t) • y + t • x)}
  have z : volume s = 0 := ae_iff.mp h
  rw [ae_iff,←measure_preimage_add_right volume (t • x)]
  have sub : (fun y => y + t • x) ⁻¹' {v | ¬p v} ⊆ (1-t) • s := by
    intro y hy
    have e : (1-t) • ((1-t)⁻¹ • y) = y := smul_inv_smul₀ (sub_ne_zero.mpr ht.symm) _
    exact ⟨(1-t)⁻¹ • y,by change ¬p (_ + _);rw [e];exact hy,e⟩
  apply measure_mono_null sub
  rw [Measure.addHaar_smul,z,mul_zero]

theorem ae_eval (p : MvPolynomial I ℝ) (hp : p ≠ 0) :
    ∀ᵐ v : I → ℝ ∂volume, MvPolynomial.eval v p ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, MvPolynomial.eval x p ≠ 0 := by
    by_contra! bad
    exact hp (MvPolynomial.funext fun x => by rw [bad,map_zero])
  have line : ∀ᵐ y : I → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
      MvPolynomial.eval ((1-t) • y + t • x) p ≠ 0 := by
    apply Eventually.of_forall
    intro y
    obtain ⟨q,e⟩ := along p x y
    have nz : q ≠ 0 := by
      intro h
      have a := e 1
      simp [h] at a
      exact hx a.symm
    exact (ae_iff.mpr (by simpa using (Polynomial.finite_setOf_isRoot nz).measure_zero volume) :
      ∀ᵐ t : ℝ ∂volume, ¬q.IsRoot t).mono fun t h => by rw [←e];exact h
  have m : MeasurableSet {z : (I → ℝ) × ℝ |
      MvPolynomial.eval ((1-z.2) • z.1 + z.2 • x) p ≠ 0} := by
    have c : Continuous fun z : (I → ℝ) × ℝ => (1-z.2) • z.1 + z.2 • x := by fun_prop
    exact (isOpen_ne_fun (p.continuous_eval.comp c) continuous_const).measurableSet
  have swap := (Measure.ae_ae_comm (p:=fun y t =>
    MvPolynomial.eval ((1-t) • y + t • x) p ≠ 0) m).mp line
  have unit : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
  obtain ⟨t,h,ht⟩ := (swap.and unit).exists
  exact affine_ae (fun v => MvPolynomial.eval v p ≠ 0) x ht h

theorem ae_independent (I : Type) [Fintype I] :
    ∀ᵐ v : I → ℝ ∂volume, AlgebraicIndependent ℚ v := by
  letI : Countable (MvPolynomial I ℚ) := inferInstanceAs (Countable ((I →₀ ℕ) →₀ ℚ))
  let f := algebraMap ℚ ℝ
  have h : ∀ᵐ v : I → ℝ ∂volume, ∀ p : MvPolynomial I ℚ, p ≠ 0 →
      MvPolynomial.aeval v p ≠ 0 := by
    apply ae_all_iff.mpr
    intro p
    by_cases z : p = 0
    · simp [z]
    have nz : MvPolynomial.map f p ≠ 0 := by
      intro e
      exact z (MvPolynomial.map_injective f f.injective (e.trans (map_zero _).symm))
    exact (ae_eval _ nz).mono fun v hv _ => by
      rwa [MvPolynomial.eval_map] at hv
  exact h.mono fun v hv => algebraicIndependent_iff_injective_aeval.mpr fun a b eq =>
    sub_eq_zero.mp (by_contra fun ne => hv _ ne (by rw [map_sub,eq,sub_self]))

end Q122
#print axioms Q122.along
#print axioms Q122.affine_ae
#print axioms Q122.ae_eval
#print axioms Q122.ae_independent

import Check119.TriGeneric
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace TriGeneric119
open Set Filter Topology
variable {T R C : Type} [Fintype T] [Fintype R] [Fintype C]
  (A : (T → ℝ) →ₗ[ℝ] (C → ℝ) →ₗ[ℝ] (R → ℝ))

omit [Fintype T] [Fintype R] [Fintype C] in
theorem ker (v : T → ℝ) : Good A v ↔ LinearMap.ker (A v) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  constructor
  · intro h x hx
    exact funext (h x fun r => congrFun hx r)
  intro h x hx c
  exact congrFun (h x (funext hx)) c

theorem isOpen_good : IsOpen {v | Good A v} := by
  simp_rw [ker, LinearMap.ker_eq_bot]
  let L : (T → ℝ) →ₗ[ℝ] (C → ℝ) →L[ℝ] (R → ℝ) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp A
  exact ContinuousLinearMap.isOpen_injective.preimage L.continuous_of_finiteDimensional

omit [Fintype T] [Fintype R] in
theorem finite_bad_line (v₀ : T → ℝ) (h : Good A v₀) (v : T → ℝ) :
    {s : ℝ | ¬ Good A (v+s • v₀)}.Finite := by
  let B := {s : ℝ | ¬ Good A (v+s • v₀)}
  obtain ⟨g,hg⟩ := (A v₀).exists_leftInverse_of_injective ((ker A v₀).mp h)
  have ex (s : ↥B) : ∃ x : C → ℝ, A (v+s.val • v₀) x = 0 ∧ x ≠ 0 := by
    have e := s.property
    change ¬ Good A (v+s.val • v₀) at e
    rw [ker, LinearMap.ker_eq_bot'] at e
    exact not_forall.mp e |>.imp fun _ hx => _root_.not_imp.mp hx
  choose x hx hn using ex
  let F : Module.End ℝ (C → ℝ) := -(g.comp (A v))
  have line (s : ↥B) : F.HasEigenvector s.val (x s) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn s⟩
    have z := congrArg g (hx s)
    rw [map_zero,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      ←LinearMap.comp_apply g (A v₀),hg,LinearMap.id_apply] at z
    exact neg_eq_of_add_eq_zero_right z
  exact finite_coe_iff.mp (F.eigenvectors_linearIndependent B x line).finite

theorem generic (v₀ : T → ℝ) (h : Good A v₀) : Universal {v | Good A v} := by
  refine ⟨isOpen_good A,fun v => ?_⟩
  have k : Tendsto (fun s : ℝ => v+s • v₀) (𝓝[≠] 0) (𝓝 v) := by
    have c : Continuous (fun s : ℝ => v+s • v₀) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  apply mem_closure_of_tendsto k
  exact ((finite_bad_line A v₀ h v).eventually_cofinite_notMem.filter_mono
    (nhdsNE_le_cofinite 0)).mono fun _ hs => not_not.mp hs
end TriGeneric119
#print axioms TriGeneric119.ker
#print axioms TriGeneric119.isOpen_good
#print axioms TriGeneric119.finite_bad_line
#print axioms TriGeneric119.generic

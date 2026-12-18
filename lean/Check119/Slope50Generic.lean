import Check119.Slope50Diff
noncomputable section
namespace Slope50
open M122Jac (lift_dual Dual)
open TrivSqZeroExt MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {F I K : Type} [Field F] [Field K] [Algebra F K] [CharZero K] {x : I → K}

theorem basis_smooth (hx : IsTranscendenceBasis F x) :
    Algebra.FormallySmooth (Algebra.adjoin F (Set.range x)) K := by
  let R := Algebra.adjoin F (Set.range x)
  let F := IntermediateField.adjoin F (Set.range x)
  letI : Algebra.IsAlgebraic F K := hx.isAlgebraic_field
  letI : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  letI : Algebra.FormallyEtale R F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  exact (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (Algebra.FormallyEtale.comp R F K)).2

theorem basis_lift (hx : IsTranscendenceBasis F x) (v : I → K) :
    ∃ d : Derivation ℤ K K, (∀ c : F, d (algebraMap F K c) = 0) ∧ ∀ i, d (x i) = v i := by
  letI := basis_smooth hx
  let y : I → Dual K := fun i => (x i,v i)
  let f := (aeval y).comp hx.1.repr
  have hx' : (fstHom F K K).comp (aeval y) = aeval x := by
    ext i
    simp [y]
  have base (r : Algebra.adjoin F (Set.range x)) : fst (f r) =
      algebraMap (Algebra.adjoin F (Set.range x)) K r :=
    (DFunLike.congr_fun hx' (hx.1.repr r)).trans (hx.1.aeval_repr _)
  obtain ⟨d,hd⟩ := lift_dual f.toRingHom base
  refine ⟨d,?_,fun i => ?_⟩
  · intro c
    have t := hd (algebraMap F (Algebra.adjoin F (Set.range x)) c)
    rw [←IsScalarTower.algebraMap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f.commutes c] at t
    exact t
  have t := hd (hx.1.aevalEquiv (X i))
  rw [hx.1.algebraMap_aevalEquiv,aeval_X] at t
  change d (x i) = snd (aeval y (hx.1.aevalEquiv.symm (hx.1.aevalEquiv (X i)))) at t
  rw [AlgEquiv.symm_apply_apply,aeval_X] at t
  exact t

theorem prescribed (hx : AlgebraicIndependent F x) (v : I → K) :
    ∃ d : Derivation ℤ K K, (∀ c : F, d (algebraMap F K c) = 0) ∧ ∀ i, d (x i) = v i := by
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn F id (Set.range x) from hx.coe_range)
  let w := Function.extend x v 0
  obtain ⟨d,k,hd⟩ := basis_lift hs (fun t => w t)
  exact ⟨d,k,fun i => (hd ⟨x i,hsub (Set.mem_range_self i)⟩).trans
    (hx.injective.extend_apply v 0 i)⟩

open MeasureTheory
theorem small [Fintype I] (x : I → ℝ) : Countable (IntermediateField.adjoin ℚ (Set.range x)) := by
  letI : Countable (MvPolynomial I ℚ) := inferInstanceAs (Countable ((I →₀ ℕ) →₀ ℚ))
  let u := fun p : MvPolynomial I ℚ × MvPolynomial I ℚ => aeval x p.1 / aeval x p.2
  have h : (↑(IntermediateField.adjoin ℚ (Set.range x)) : Set ℝ) ⊆ Set.range u := by
    intro a ha
    obtain ⟨s,t,e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x a).mp ha
    exact ⟨(s,t),e.symm⟩
  exact (Set.countable_range u).mono h

theorem ae_independent (F I : Type) [Field F] [Algebra F ℝ] [Countable F] [Fintype I] :
    ∀ᵐ v : I → ℝ ∂volume, AlgebraicIndependent F v := by
  letI : Countable (MvPolynomial I F) := inferInstanceAs (Countable ((I →₀ ℕ) →₀ F))
  let f := algebraMap F ℝ
  have h : ∀ᵐ v : I → ℝ ∂volume, ∀ p : MvPolynomial I F, p ≠ 0 →
      MvPolynomial.aeval v p ≠ 0 := by
    apply ae_all_iff.mpr
    intro p
    by_cases z : p = 0
    · simp [z]
    have nz : MvPolynomial.map f p ≠ 0 := by
      intro e
      exact z (MvPolynomial.map_injective f f.injective (e.trans (map_zero _).symm))
    exact (Q122.ae_eval _ nz).mono fun v hv _ => by
      rwa [MvPolynomial.eval_map] at hv
  exact h.mono fun v hv => algebraicIndependent_iff_injective_aeval.mpr fun a b eq =>
    sub_eq_zero.mp (by_contra fun ne => hv _ ne (by rw [map_sub,eq,sub_self]))


def Free {I J : Type} (x : I → ℝ) (c : J → ℝ) :=
  ∀ u : I → ℝ, ∃ a : D, (∀ j, a (c j) = 0) ∧ ∀ i, a (x i) = u i

theorem ae_free {J : Type} [Fintype J] (c : J → ℝ) (I : Type) [Fintype I] :
    ∀ᵐ v : I → ℝ ∂volume, Free v c := by
  let K := IntermediateField.adjoin ℚ (Set.range c)
  letI : Countable K := small c
  apply (ae_independent K I).mono
  intro v hv u
  obtain ⟨a,h,g⟩ := prescribed hv u
  exact ⟨a,fun j => h ⟨c j,IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩,g⟩
end Slope50
#print axioms Slope50.prescribed
#print axioms Slope50.small
#print axioms Slope50.ae_free

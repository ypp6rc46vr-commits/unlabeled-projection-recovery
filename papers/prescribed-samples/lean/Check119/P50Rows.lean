import Check119.P50Base
namespace P50
open Module Submodule Set Q122 Algebra
variable {d : ℕ} {I : Type} [Fintype I]
abbrev Vec (d : ℕ) := Fin d → ℝ

theorem row (E : IntermediateField ℚ ℝ) (v : Vec d) (A : Set (Vec d))
    (z : ∀ x ∈ A, ∑ j,x j * v j = 0) (c : ℝ) (nz : c ≠ 0)
    (m : ∀ x ∈ A, ∀ j,x j/c ∈ E) :
    finrank ℝ (span ℝ A) + finrank E (LinearMap.range (lin E v)) ≤ d := by
  let S := LinearMap.ker (lin E v)
  have inc : span ℝ A ≤ realify (S.map (extVec E)) := by
    apply span_le.mpr
    intro x hx
    let y := fun j => (⟨x j/c,m x hx j⟩ : E)
    have hy : y ∈ S := by
      apply LinearMap.mem_ker.mpr
      change (∑ j,y j • v j) = 0
      simp only [Algebra.smul_def]
      change (∑ j,(x j/c) * v j) = 0
      simp only [div_mul_eq_mul_div]; simp only [div_eq_mul_inv,←Finset.sum_mul,z x hx,zero_mul]
    have he : c • extVec E y = x := by
      funext j
      change c * (x j/c) = x j
      exact mul_div_cancel₀ _ nz
    have mem : extVec E y ∈ realify (S.map (extVec E)) :=
      subset_span (show extVec E y ∈ S.map (extVec E) from ⟨y,hy,rfl⟩)
    exact he ▸ (realify (S.map (extVec E))).smul_mem c mem
  have a := (Submodule.finrank_mono inc).trans ((updim _).trans (Submodule.finrank_map_le _ _))
  have b := (lin E v).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at b
  unfold S at a
  omega

theorem total (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v) (A : I → Set (Vec d))
    (z : ∀ i, ∀ x ∈ A i, ∑ j,x j * v (i,j) = 0) (c : ℝ) (nz : c ≠ 0)
    (E : IntermediateField ℚ ℝ) {T : ℕ} (le : trdeg ℚ E ≤ T)
    (m : ∀ i, ∀ x ∈ A i, ∀ j,x j/c ∈ E) :
    (∑ i,finrank ℝ (span ℝ (A i))) ≤ T := by
  let u := fun i j => v (i,j)
  let n := fun i => finrank E (LinearMap.range (lin E (u i)))
  let J := Σ i : I, Fin (n i)
  let x := fun j : J => free E (u j.1) j.2
  have cover (p : I × Fin d) : v p ∈ IntermediateField.adjoin E (range x) := by
    apply generate E (u p.1) _ _ p.2
    intro j
    exact IntermediateField.subset_adjoin _ _ ⟨⟨p.1,j⟩,rfl⟩
  have lower := count v hv E le x cover
  simp only [J,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin] at lower
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row E (u i) (A i) (z i) c nz (m i))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at upper
  exact Nat.le_of_add_le_add_right (upper.trans lower)
end P50

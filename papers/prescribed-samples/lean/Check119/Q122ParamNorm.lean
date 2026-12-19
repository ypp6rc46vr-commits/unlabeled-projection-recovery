import Check119.Q122Param
namespace Q122
open Algebra Set Module
variable {I : Type} [Fintype I] {d t r : ℕ}

theorem extend (K : IntermediateField ℚ ℝ) (le : trdeg ℚ K ≤ t)
    {J : Type} [Fintype J] (x : J → ℝ) :
    trdeg ℚ ((IntermediateField.adjoin K (range x)).restrictScalars ℚ) ≤
      ((t + Fintype.card J : ℕ) : Cardinal) := by
  let E := IntermediateField.adjoin K (range x)
  letI : FaithfulSMul K E := (faithfulSMul_iff_algebraMap_injective K E).mpr (algebraMap K E).injective
  change trdeg ℚ E ≤ _
  rw [←trdeg_add_eq ℚ K,Nat.cast_add]
  exact add_le_add le (trdeg_adjoin K x)

theorem param_over (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (A : I → Fin 4 → Fin d → ℝ) (zero : ∀ i k, (∑ j, A i k j * v (i,j)) = 0)
    (K : IntermediateField ℚ ℝ) (le : trdeg ℚ K ≤ t) {J : Type} [Fintype J] (x : J → ℝ)
    (mem : ∀ i k j, A i k j ∈ IntermediateField.adjoin K (range x)) :
    ∑ i, (Matrix.of (A i)).rank ≤ t + Fintype.card J :=
  param v hv A zero _ (fun i k j => (IntermediateField.mem_restrictScalars ℚ).mpr (mem i k j))
    (extend K le x)

theorem rank_scale (A : Fin 4 → Fin d → ℝ) (c : ℝ) :
    (Matrix.of (fun i j => c * A i j)).rank ≤ (Matrix.of A).rank := by
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change c • (Matrix.of A).row i ∈ Submodule.span ℝ (range (Matrix.of A).row)
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

theorem rank_div (A : Fin 4 → Fin d → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of (fun i j => A i j / c)).rank = (Matrix.of A).rank := by
  apply le_antisymm
  · simpa only [div_eq_inv_mul] using rank_scale A c⁻¹
  simpa only [mul_div_cancel₀ _ hc] using rank_scale (fun i j => A i j / c) c

theorem factor_bound (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (A : I → Fin 4 → Fin d → ℝ) (zero : ∀ i k, (∑ j, A i k j * v (i,j)) = 0)
    (K : IntermediateField ℚ ℝ) (le : trdeg ℚ K ≤ t)
    (D : I → Fin 4 → Fin r → ℝ) (mem : ∀ i k l, D i k l ∈ K)
    (F : Fin r → Fin d → ℝ) (nz : ∃ l j, F l j ≠ 0)
    (fact : ∀ i k j, A i k j = ∑ l, D i k l * F l j) :
    ∑ i, (Matrix.of (A i)).rank < r*d + t := by
  classical
  obtain ⟨l,j,hc⟩ := nz
  let c := F l j
  let J := {p : Fin r × Fin d // p ≠ (l,j)}
  let x := fun p : J => F p.val.1 p.val.2 / c
  let E := IntermediateField.adjoin K (range x)
  have he (u : Fin r) (w : Fin d) : F u w / c ∈ E := by
    by_cases eq : (u,w) = (l,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [div_self hc]
      exact E.one_mem
    exact IntermediateField.subset_adjoin K _ ⟨⟨(u,w),eq⟩,rfl⟩
  let B := fun i k j => A i k j / c
  have hz (i k) : (∑ w, B i k w * v (i,w)) = 0 := by
    simp only [B,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,←Finset.sum_mul,zero,zero_mul]
  have hm (i k w) : B i k w ∈ E := by
    rw [show B i k w = A i k w / c from rfl,fact,div_eq_mul_inv,Finset.sum_mul]
    apply E.sum_mem
    intro u _
    rw [mul_assoc,←div_eq_mul_inv]
    exact E.mul_mem (E.algebraMap_mem ⟨D i k u,mem i k u⟩) (he u w)
  have h := param_over v hv B hz K le x hm
  have card : Fintype.card J = r*d-1 := by
    unfold J
    rw [Fintype.card_subtype_compl (fun p => p = (l,j)),Fintype.card_subtype_eq,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have eq (i) : (Matrix.of (B i)).rank = (Matrix.of (A i)).rank := rank_div _ hc
  simp_rw [eq,card] at h
  have p := Nat.mul_pos (Nat.zero_lt_of_lt l.isLt) (Nat.zero_lt_of_lt j.isLt)
  omega
end Q122
#print axioms Q122.extend
#print axioms Q122.param_over
#print axioms Q122.rank_scale
#print axioms Q122.rank_div
#print axioms Q122.factor_bound

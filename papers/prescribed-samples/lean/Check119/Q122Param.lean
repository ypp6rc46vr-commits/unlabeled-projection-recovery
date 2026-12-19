import Check119.Q122ParamRow
namespace Q122
open Algebra Set Module
variable {I : Type} [Fintype I] {d T : ℕ}

theorem param (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (A : I → Fin 4 → Fin d → ℝ) (zero : ∀ i k, (∑ j, A i k j * v (i,j)) = 0)
    (K : IntermediateField ℚ ℝ) (mem : ∀ i k j, A i k j ∈ K) (le : trdeg ℚ K ≤ T) :
    ∑ i, (Matrix.of (A i)).rank ≤ T := by
  let u := fun i j => v (i,j)
  let n := fun i => finrank K (LinearMap.range (lin K (u i)))
  let J := Σ i : I, Fin (n i)
  let x := fun j : J => free K (u j.1) j.2
  have cover (p : I × Fin d) : v p ∈ IntermediateField.adjoin K (range x) := by
    apply generate K (u p.1) _ _ p.2
    intro j
    exact IntermediateField.subset_adjoin _ _ ⟨⟨p.1,j⟩,rfl⟩
  have lower := count v hv K le x cover
  simp only [J,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin] at lower
  have row (i) : (Matrix.of (A i)).rank + n i ≤ d :=
    row_bound K (u i) (A i) (zero i) (fun k j => ⟨⟨A i k j,mem i k j⟩,rfl⟩)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at upper
  exact Nat.le_of_add_le_add_right (upper.trans lower)

theorem param_adjoin (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (A : I → Fin 4 → Fin d → ℝ) (zero : ∀ i k, (∑ j, A i k j * v (i,j)) = 0)
    {J : Type} [Fintype J] (x : J → ℝ)
    (mem : ∀ i k j, A i k j ∈ IntermediateField.adjoin ℚ (range x)) :
    ∑ i, (Matrix.of (A i)).rank ≤ Fintype.card J :=
  param v hv A zero _ mem (trdeg_adjoin ℚ x)

theorem impossible (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (A : I → Fin 4 → Fin d → ℝ) (zero : ∀ i k, (∑ j, A i k j * v (i,j)) = 0)
    (r t : ℕ) (pos : 0 < r*d) (x : Fin (t + r*d - 1) → ℝ)
    (mem : ∀ i k j, A i k j ∈ IntermediateField.adjoin ℚ (range x))
    (large : r*d + t ≤ ∑ i, (Matrix.of (A i)).rank) : False := by
  have h := param_adjoin v hv A zero x mem
  rw [Fintype.card_fin] at h
  omega

end Q122
#print axioms Q122.param
#print axioms Q122.param_adjoin
#print axioms Q122.impossible

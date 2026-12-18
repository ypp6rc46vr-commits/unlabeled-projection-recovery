import Check119.HeptAxes52Values
set_option maxHeartbeats 1000000
namespace Hept52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem threeBudget (c : Case v X Y σ) (F : Fin 3 → Vec d) (f : Fin 3 → Module.Dual ℝ (Vec d))
    (z : Fin 3 → ℝ) (nz : F 0 ≠ 0)
    (tinyf : ∀ k j,f k (X 0-Y j)=0 ∨ f k (X 0-Y j)=1 ∨ f k (X 0-Y j)=z k)
    (rep : ∀ j,(∑ k,f k (X 0-Y j) • F k) = X 0-Y j) : False := by
  let E := IntermediateField.adjoin ℚ (Set.range z)
  have tr : Algebra.trdeg ℚ E ≤ (↑(3:ℕ) : Cardinal) := Q122.trdeg_adjoin ℚ z
  let A : I → Fin 4 → Vec d := fun i _ => X 0-Y (σ i 0)
  have pos (i) : 1 ≤ (Matrix.of (A i)).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have sub : span ℝ {A i 0} ≤ span ℝ (Set.range (Matrix.of (A i)).row) :=
      span_mono (Set.singleton_subset_iff.mpr ⟨0,rfl⟩)
    have ne : A i 0 ≠ 0 := sub_ne_zero.mpr (c.off _ _)
    rw [←finrank_span_singleton (K:=ℝ) ne]
    exact Submodule.finrank_mono sub
  let D : I → Fin 4 → Fin 3 → ℝ := fun i _ k => f k (X 0-Y (σ i 0))
  have mem (i p k) : D i p k ∈ E := by
    unfold D
    rcases tinyf k (σ i 0) with e|e|e
    · rw [e];exact E.zero_mem
    · rw [e];exact E.one_mem
    rw [e];exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self k)
  have pn : ∃ l j,F l j≠0 := by
    obtain ⟨j,h⟩ := Function.ne_iff.mp nz
    exact ⟨0,j,h⟩
  have fact (i k j) : A i k j = ∑ x,D i k x * F x j := by
    simpa only [D,A,sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] using
      congrFun (rep (σ i 0)).symm j
  have q := Q122.factor_bound v c.alg A (fun i _ => c.z i 0) E tr D mem F pn fact
  have bnd := sum_le_sum (s:=univ) (fun i _ => pos i)
  have lt : Fintype.card I < 3*d+3 := by simpa using bnd.trans_lt q
  exact lt.ne c.m

theorem contains (X Y : Side 6 d) (g : P50.Perm 6) : line X Y g ≤ hull X Y := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact sub_mem (subset_span (Or.inl (Set.mem_range_self _)))
    (subset_span (Or.inr (Set.mem_range_self _)))

end
end Hept52.Case
#print axioms Hept52.Case.threeBudget
#print axioms Hept52.Case.contains

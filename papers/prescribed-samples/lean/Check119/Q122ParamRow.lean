import Check119.Q122ParamField
namespace Q122
open Algebra Module Set
variable {d : ℕ} (K : Type) [Field K] [Algebra K ℝ]

noncomputable def lin (v : Fin d → ℝ) : (Fin d → K) →ₗ[K] ℝ where
  toFun x := ∑ j, x j • v j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem coord_mem (v : Fin d → ℝ) (j : Fin d) : v j ∈ LinearMap.range (lin K v) := by
  refine ⟨fun k => if k = j then 1 else 0,?_⟩
  change (∑ k : Fin d, (if k = j then (1:K) else 0) • v k) = _
  simp [ite_smul]

noncomputable def extVec : (Fin d → K) →ₗ[K] (Fin d → ℝ) where
  toFun x := fun j => algebraMap K ℝ (x j)
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp [Algebra.smul_def]

theorem image_bound (S : Submodule K (Fin d → K)) (A : Fin 4 → Fin d → ℝ)
    (inc : ∀ i, ∃ x ∈ S, extVec K x = A i) :
    (Matrix.of A).rank ≤ finrank K S := by
  let b := finBasis K S
  let g := fun j => extVec K (b j).val
  let U := Submodule.span ℝ (range g)
  have h : Submodule.span ℝ (range (Matrix.of A).row) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change A i ∈ U
    obtain ⟨x,hx,he⟩ := inc i
    let y : S := ⟨x,hx⟩
    have e := congrArg ((extVec K).comp S.subtype) (b.sum_repr y)
    rw [map_sum] at e
    change _ = extVec K x at e
    rw [←he,←e]
    apply U.sum_mem
    intro j _
    rw [map_smul]
    change _ • g j ∈ U
    exact U.smul_of_tower_mem _ (Submodule.subset_span (mem_range_self j))
  rw [Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono h).trans ?_
  simpa using (finrank_range_le_card (R:=ℝ) g)

theorem row_bound (v : Fin d → ℝ) (A : Fin 4 → Fin d → ℝ)
    (zero : ∀ k, (∑ j, A k j * v j) = 0)
    (mem : ∀ k j, ∃ y : K, algebraMap K ℝ y = A k j) :
    (Matrix.of A).rank + finrank K (LinearMap.range (lin K v)) ≤ d := by
  have b : (Matrix.of A).rank ≤ finrank K (LinearMap.ker (lin K v)) := by
    apply image_bound
    intro k
    choose x hx using mem k
    refine ⟨x,LinearMap.mem_ker.mpr ?_,funext hx⟩
    change (∑ j, x j • v j) = 0
    simp_rw [Algebra.smul_def,hx]
    exact zero k
  have e := (lin K v).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at e
  omega

noncomputable def free (v : Fin d → ℝ) :=
  fun j => (finBasis K (LinearMap.range (lin K v)) j).val

theorem generate (v : Fin d → ℝ) (E : IntermediateField K ℝ) (gen : ∀ j, free K v j ∈ E)
    (j : Fin d) : v j ∈ E := by
  let U := LinearMap.range (lin K v)
  let x : U := ⟨v j,coord_mem K v j⟩
  have e := congrArg U.subtype ((finBasis K U).sum_repr x)
  rw [map_sum] at e
  change _ = v j at e
  rw [←e]
  apply E.sum_mem
  intro k _
  rw [map_smul]
  exact E.smul_mem (gen k)

end Q122
#print axioms Q122.coord_mem
#print axioms Q122.image_bound
#print axioms Q122.row_bound
#print axioms Q122.generate

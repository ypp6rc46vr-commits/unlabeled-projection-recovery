import Check119.P50Bound
namespace P50
open Module Submodule Set Algebra
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
def price (a b r k : ℕ) := k*(a-k)+r*(b-(r-k))

theorem chart (f : ι → Vec d) (g : κ → Vec d) :
    let S := span ℝ (range f ∪ range g)
    let r := finrank ℝ S
    let k := finrank ℝ (span ℝ (range f))
    ∃ K : IntermediateField ℚ ℝ, trdeg ℚ K ≤ (price (Fintype.card ι) (Fintype.card κ) r k : Cardinal) ∧
      ∃ R : Submodule K (Vec d), FiniteDimensional K R ∧ finrank K R ≤ finrank ℝ (realify R) ∧
      (∀ i,f i ∈ R) ∧ (∀ i,g i ∈ R) := by
  classical
  intro S r k
  let a : ι → S := fun i => ⟨f i,subset_span (Or.inl (mem_range_self i))⟩
  let b : κ → S := fun i => ⟨g i,subset_span (Or.inr (mem_range_self i))⟩
  let e := evalEquiv ℝ S
  have sep (z : Dual ℝ S) (nz : z ≠ 0) :
      (∃ i,e (a i) z ≠ 0) ∨ (∃ i,e (b i) z ≠ 0) := by
    by_contra! h
    have le : S ≤ (LinearMap.ker z).map S.subtype := by
      apply span_le.mpr
      rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨a i,LinearMap.mem_ker.mpr (h.1 i),rfl⟩
      exact ⟨b i,LinearMap.mem_ker.mpr (h.2 i),rfl⟩
    apply nz
    ext x
    obtain ⟨y,hy,he⟩ := le x.property
    rw [←show y=x from Subtype.ext he]
    exact LinearMap.mem_ker.mp hy
  have rk : finrank ℝ (Dual ℝ S) = r := by
    simp [r]
  have hk : finrank ℝ (span ℝ (range (e ∘ a))) = k := by
    have w := (Submodule.equivMapOfInjective _ S.subtype_injective (span ℝ (range a))).finrank_eq
    rw [Submodule.map_span,←Set.range_comp] at w
    rw [range_comp,←Submodule.map_span]
    exact (e.finrank_map_eq _).trans w
  obtain ⟨K,le,B,ma,mb⟩ := Q122.two_families (e ∘ a) (e ∘ b) sep rk hk
  let u := S.subtype.comp e.symm.toLinearMap
  let t := fun i => u (B.coord i)
  let R := span K (range t)
  have inc (x : S) (hx : ∀ i,e x (B i) ∈ K) : x.val ∈ R := by
    have h := congrArg u (B.sum_dual_apply_smul_coord (e x))
    rw [map_sum,show u (e x)=x.val by simp [u]] at h
    rw [←h]
    apply R.sum_mem
    intro i _
    rw [map_smul]
    exact R.smul_mem (⟨e x (B i),hx i⟩ : K) (subset_span (mem_range_self (f:=t) i))
  have fi (i) := inc (a i) (fun j => ma j i)
  have gi (i) := inc (b i) (fun j => mb j i)
  have sub : S ≤ realify R := by
    apply span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact subset_span (fi i)
    exact subset_span (gi i)
  refine ⟨K,le,R,(fg_iff_finiteDimensional _).mp (fg_span (finite_range t)),?_,fi,gi⟩
  exact (finrank_range_le_card (R:=K) t).trans (by rw [Fintype.card_fin]; exact Submodule.finrank_mono sub)
end P50

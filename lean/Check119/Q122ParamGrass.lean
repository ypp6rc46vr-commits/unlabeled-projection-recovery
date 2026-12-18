import Check119.Q122ParamNorm
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Q122
open Algebra Set Module
open scoped Classical

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {r t : ℕ}

theorem pivot (f : ι → Dual ℝ V) (sep : ∀ z : V, z ≠ 0 → ∃ i, f i z ≠ 0)
    (hr : finrank ℝ V = r) :
    ∃ a : Fin r → ι, Function.Injective a ∧ ∃ b : Basis (Fin r) ℝ V,
      ∀ i j, f (a i) (b j) = if i = j then 1 else 0 := by
  have sp : Submodule.span ℝ (range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z nz
    obtain ⟨i,h⟩ := sep z nz
    exact ⟨f i,mem_range_self i,h⟩
  obtain ⟨J,g,inj,e,ind⟩ := exists_linearIndependent' ℝ f
  letI := Fintype.ofInjective g inj
  let c : Basis J ℝ (Dual ℝ V) := Basis.mk ind (e.trans sp).ge
  let b := c.dualBasis.map (evalEquiv ℝ V).symm
  let u : J ≃ Fin r := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans hr)
  refine ⟨g ∘ u.symm, inj.comp u.symm.injective, b.reindex u,?_⟩
  intro i j
  rw [Basis.reindex_apply,Function.comp_apply]
  have h (k : J) : f (g k) = c k := (Basis.mk_apply ind (e.trans sp).ge k).symm
  rw [h,show b = _ from rfl,Basis.map_apply,apply_evalEquiv_symm_apply,c.dualBasis_apply_self]
  simp

theorem grass_forms (f : ι → Dual ℝ V) (sep : ∀ z : V, z ≠ 0 → ∃ i, f i z ≠ 0)
    (hr : finrank ℝ V = r) (K : IntermediateField ℚ ℝ) (ht : trdeg ℚ K ≤ t) :
    ∃ E : IntermediateField ℚ ℝ, K ≤ E ∧
      trdeg ℚ E ≤ ((t + r * (Fintype.card ι - r) : ℕ) : Cardinal) ∧
      ∃ b : Basis (Fin r) ℝ V, ∀ j i, f i (b j) ∈ E := by
  obtain ⟨a,inj,b,eq⟩ := pivot f sep hr
  let J := Fin r × {i : ι // i ∉ range a}
  let x := fun p : J => f p.2.val (b p.1)
  let E := (IntermediateField.adjoin K (range x)).restrictScalars ℚ
  have card : Fintype.card J = r * (Fintype.card ι - r) := by
    unfold J
    rw [Fintype.card_prod,Fintype.card_subtype_compl (fun i => i ∈ range a)]
    have e := Fintype.card_congr (Equiv.ofInjective a inj)
    rw [←e,Fintype.card_fin]
  refine ⟨E,?_,by rw [←card];exact extend K ht x,b,?_⟩
  · exact fun y hy => (IntermediateField.adjoin K (range x)).algebraMap_mem ⟨y,hy⟩
  intro j i
  by_cases m : i ∈ range a
  · obtain ⟨k,rfl⟩ := m
    rw [eq]
    split
    · exact E.one_mem
    exact E.zero_mem
  exact IntermediateField.subset_adjoin K (range x) ⟨⟨j,⟨i,m⟩⟩,rfl⟩

theorem rational_field :
    ∃ K : IntermediateField ℚ ℝ, trdeg ℚ K ≤ ((0 : ℕ) : Cardinal) := by
  have h := trdeg_adjoin ℚ (Empty.elim : Empty → ℝ)
  exact ⟨_,by simpa using h⟩

theorem grassmann (U : Submodule ℝ (ι → ℝ)) (hr : finrank ℝ U = r) :
    ∃ K : IntermediateField ℚ ℝ, trdeg ℚ K ≤ ((r * (Fintype.card ι - r) : ℕ) : Cardinal) ∧
      ∃ b : Basis (Fin r) ℝ U, ∀ j i, (b j).val i ∈ K := by
  let f := fun i => (LinearMap.proj (R:=ℝ) i).comp U.subtype
  have sep (z : U) (nz : z ≠ 0) : ∃ i, f i z ≠ 0 := by
    by_contra! e
    exact nz (Subtype.ext (funext e))
  obtain ⟨K,h⟩ := rational_field
  obtain ⟨E,_,le,b,mem⟩ := grass_forms f sep hr K h
  rw [zero_add] at le
  exact ⟨E,le,b,mem⟩
end Q122
#print axioms Q122.pivot
#print axioms Q122.grass_forms
#print axioms Q122.rational_field
#print axioms Q122.grassmann

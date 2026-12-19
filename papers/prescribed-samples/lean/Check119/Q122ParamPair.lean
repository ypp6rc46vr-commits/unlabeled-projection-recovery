import Check119.Q122ParamInside
namespace Q122
open Algebra Set Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {r k : ℕ}

/-- A joint coordinate chart, with the first family allowed a prescribed rank. -/
theorem two_families {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : ι → Dual ℝ V) (g : κ → Dual ℝ V)
    (sep : ∀ z : V, z ≠ 0 → (∃ i, f i z ≠ 0) ∨ (∃ i, g i z ≠ 0))
    (hr : finrank ℝ V = r) (hk : finrank ℝ (Submodule.span ℝ (range f)) = k) :
    ∃ K : IntermediateField ℚ ℝ, trdeg ℚ K ≤
      ((k*(Fintype.card ι-k)+r*(Fintype.card κ-(r-k)) : ℕ) : Cardinal) ∧
      ∃ b : Basis (Fin r) ℝ V, (∀ j i, f i (b j) ∈ K) ∧ (∀ j i, g i (b j) ∈ K) := by
  let S := Submodule.span ℝ (range f)
  let W := S.dualCoannihilator
  have dim : k + finrank ℝ W = r := by
    rw [←hr,←hk]
    exact Subspace.finrank_add_finrank_dualCoannihilator_eq S
  have ff (x : W) (i) : f i x.val = 0 :=
    (Submodule.mem_dualCoannihilator _).mp x.property _ (Submodule.subset_span (mem_range_self i))
  let g' := fun i => (g i).comp W.subtype
  have gsep (x : W) (hx : x ≠ 0) : ∃ i, g' i x ≠ 0 := by
    rcases sep x.val (fun e => hx (Subtype.ext e)) with ⟨i,hi⟩|h
    · exact (hi (ff x i)).elim
    exact h
  obtain ⟨a,inj,b,eq⟩ := pivot g' gsep (show finrank ℝ W = r-k by omega)
  let p := LinearMap.pi fun j => g (a j)
  have ph : p.comp W.subtype = b.equivFun.toLinearMap := by
    apply b.ext
    intro j
    funext l
    change g' (a l) (b j) = b.equivFun (b j) l
    simp [eq,Basis.equivFun_self,eq_comm]
  have bij : Function.Bijective (p.comp W.subtype) := by rw [ph];exact b.equivFun.bijective
  obtain ⟨e,he⟩ := split_basis W p bij
  have card := e.finrank_eq
  rw [finrank_prod,hr] at card
  let U := LinearMap.ker p
  have uk : finrank ℝ U = k := by unfold U;omega
  let f' := fun i => (f i).comp U.subtype
  have fsep (x : U) (hx : x ≠ 0) : ∃ i, f' i x ≠ 0 := by
    by_contra! bad
    have wx : x.val ∈ W := by
      change x.val ∈ ((Submodule.span ℝ (range f)).dualCoannihilator : Set V)
      rw [Submodule.coe_dualCoannihilator_span]
      rintro _ ⟨i,rfl⟩
      exact bad i
    have m : (⟨x.val,wx⟩ : W) = 0 := bij.1 (by
      rw [map_zero];exact LinearMap.mem_ker.mp x.property)
    exact hx (Subtype.ext (congrArg (fun z : W => z.val) m))
  obtain ⟨K,hK⟩ := rational_field
  obtain ⟨E,_,le,c,hc⟩ := grass_forms f' fsep uk K hK
  rw [zero_add] at le
  let B := (b.prod c).map e
  let J := {i : κ // i ∉ range a}
  let u : Fin r ≃ (Fin (r-k) ⊕ Fin k) :=
    (Fintype.equivFinOfCardEq ((finrank_eq_card_basis B).symm.trans hr)).symm
  let C := B.reindex u.symm
  let y := fun q : Fin r × J => g q.2.val (C q.1)
  let L := (IntermediateField.adjoin E (range y)).restrictScalars ℚ
  have sub : E ≤ L :=
    fun z hz => (IntermediateField.adjoin E (range y)).algebraMap_mem ⟨z,hz⟩
  have cj : Fintype.card (Fin r × J) = r * (Fintype.card κ - (r-k)) := by
    unfold J
    rw [Fintype.card_prod,Fintype.card_subtype_compl (fun i => i ∈ range a),
      ← Fintype.card_congr (Equiv.ofInjective a inj),Fintype.card_fin,Fintype.card_fin]
  refine ⟨L,by rw [←cj];exact extend E le y,C,?_,?_⟩
  · intro j i
    apply sub
    unfold C B
    rw [Basis.reindex_apply,Basis.map_apply,Basis.prod_apply]
    cases u.symm.symm j with
    | inl l =>
      change f i (e (b l,0)) ∈ E
      rw [he,Submodule.coe_zero,add_zero,ff]
      exact E.zero_mem
    | inr l =>
      change f i (e (0,c l)) ∈ E
      rw [he,Submodule.coe_zero,zero_add]
      exact hc l i
  intro j i
  by_cases m : i ∈ range a
  · obtain ⟨l,rfl⟩ := m
    unfold C B
    rw [Basis.reindex_apply,Basis.map_apply,Basis.prod_apply]
    cases u.symm.symm j with
    | inl h =>
      change g (a l) (e (b h,0)) ∈ L
      rw [he,Submodule.coe_zero,add_zero]
      change g' (a l) (b h) ∈ L
      rw [eq]
      split
      · exact L.one_mem
      exact L.zero_mem
    | inr h =>
      change g (a l) (e (0,c h)) ∈ L
      rw [he,Submodule.coe_zero,zero_add]
      have z : g (a l) (c h).val = 0 := congrFun (LinearMap.mem_ker.mp (c h).property) l
      rw [z]
      exact L.zero_mem
  exact IntermediateField.subset_adjoin E (range y) ⟨⟨j,⟨i,m⟩⟩,rfl⟩

theorem two_groups (f g : Fin 3 → Dual ℝ V)
    (sep : ∀ z : V, z ≠ 0 → (∃ i, f i z ≠ 0) ∨ (∃ i, g i z ≠ 0))
    (hr : finrank ℝ V = r) (hk : finrank ℝ (Submodule.span ℝ (range f)) = k) :
    ∃ K : IntermediateField ℚ ℝ, trdeg ℚ K ≤ ((k*(3-k)+r*(3-(r-k)) : ℕ) : Cardinal) ∧
      ∃ b : Basis (Fin r) ℝ V, (∀ j i, f i (b j) ∈ K) ∧ (∀ j i, g i (b j) ∈ K) := by
  simpa only [Fintype.card_fin] using two_families f g sep hr hk

end Q122
#print axioms Q122.two_families
#print axioms Q122.two_groups

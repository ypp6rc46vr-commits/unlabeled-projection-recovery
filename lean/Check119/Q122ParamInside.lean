import Check119.Q122ParamGrass
import Mathlib.LinearAlgebra.Prod
namespace Q122
open Algebra Set Module
open scoped Classical
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {s r t : ℕ}

omit [FiniteDimensional ℝ V] in
theorem split_basis (W : Submodule ℝ V) (p : V →ₗ[ℝ] (Fin s → ℝ))
    (bij : Function.Bijective (p.comp W.subtype)) :
    ∃ e : (W × LinearMap.ker p) ≃ₗ[ℝ] V, ∀ w y, e (w,y) = w.val + y.val := by
  let f := W.subtype.coprod (LinearMap.ker p).subtype
  have bi : Function.Bijective f := by
    constructor
    · rintro ⟨w,y⟩ ⟨z,u⟩ e
      change w.val + y.val = z.val + u.val at e
      have pe := congrArg p e
      rw [map_add,map_add,LinearMap.mem_ker.mp y.property,LinearMap.mem_ker.mp u.property,
        add_zero,add_zero] at pe
      have we : w = z := bij.1 pe
      subst z
      exact Prod.ext rfl (Subtype.ext (add_left_cancel e))
    intro x
    obtain ⟨w,hw⟩ := bij.2 (p x)
    change p w.val = p x at hw
    exact ⟨(w,⟨x-w.val,LinearMap.mem_ker.mpr (by rw [map_sub,hw,sub_self])⟩),
      show w.val + (x-w.val) = x from add_sub_cancel _ _⟩
  exact ⟨LinearEquiv.ofBijective f bi,fun _ _ => rfl⟩

theorem grass_through (f : ι → Dual ℝ V) (sep : ∀ z : V, z ≠ 0 → ∃ i, f i z ≠ 0)
    (hr : finrank ℝ V = r) (K : IntermediateField ℚ ℝ) (ht : trdeg ℚ K ≤ t)
    (W : Submodule ℝ V) (b : Basis (Fin s) ℝ W) (mem : ∀ j i, f i (b j).val ∈ K) :
    ∃ E : IntermediateField ℚ ℝ, K ≤ E ∧
      trdeg ℚ E ≤ ((t + (r-s) * (Fintype.card ι - r) : ℕ) : Cardinal) ∧
      ∃ c : Basis (Fin r) ℝ V, ∀ j i, f i (c j) ∈ E := by
  have w : finrank ℝ W = s := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  let g := fun i => (f i).comp W.subtype
  have sep' (z : W) (ne : z ≠ 0) : ∃ i, g i z ≠ 0 := sep z.val (fun e => ne (Subtype.ext e))
  obtain ⟨a,inj,c,eq⟩ := pivot g sep' w
  let p := LinearMap.pi fun j => f (a j)
  have h : p.comp W.subtype = c.equivFun.toLinearMap := by
    apply c.ext
    intro j
    funext k
    change g (a k) (c j) = c.equivFun (c j) k
    simp [eq,Basis.equivFun_self,eq_comm]
  have bij : Function.Bijective (p.comp W.subtype) := by rw [h];exact c.equivFun.bijective
  obtain ⟨e,he⟩ := split_basis W p bij
  have d := e.finrank_eq
  rw [finrank_prod,w,hr] at d
  have d' : finrank ℝ (LinearMap.ker p) = r-s := by omega
  let J := {i : ι // i ∉ range a}
  let g' := fun j : J => (f j.val).comp (LinearMap.ker p).subtype
  have cut (y : LinearMap.ker p) (i) : f (a i) y.val = 0 := congrFun (LinearMap.mem_ker.mp y.property) i
  have sep'' (z : LinearMap.ker p) (ne : z ≠ 0) : ∃ j, g' j z ≠ 0 := by
    obtain ⟨i,hi⟩ := sep z.val (fun h => ne (Subtype.ext h))
    have m : i ∉ range a := by rintro ⟨k,rfl⟩; exact hi (cut z k)
    exact ⟨⟨i,m⟩,hi⟩
  obtain ⟨E,sub,le,u,hu⟩ := grass_forms g' sep'' d' K ht
  have cj : Fintype.card J - (r-s) = Fintype.card ι - r := by
    unfold J
    rw [Fintype.card_subtype_compl (fun i => i ∈ range a),
      ← Fintype.card_congr (Equiv.ofInjective a inj),Fintype.card_fin]
    omega
  rw [cj] at le
  let B := (b.prod u).map e
  let v : Fin s ⊕ Fin (r-s) ≃ Fin r :=
    Fintype.equivFinOfCardEq ((finrank_eq_card_basis B).symm.trans hr)
  refine ⟨E,sub,le,B.reindex v,?_⟩
  intro j i
  rw [Basis.reindex_apply]
  generalize v.symm j = k
  unfold B
  rw [Basis.map_apply,Basis.prod_apply]
  cases k with
  | inl k =>
    change f i (e (b k,0)) ∈ E
    rw [he,Submodule.coe_zero,add_zero]
    exact sub (mem k i)
  | inr k =>
    change f i (e (0,u k)) ∈ E
    rw [he,Submodule.coe_zero,zero_add]
    by_cases m : i ∈ range a
    · obtain ⟨l,rfl⟩ := m
      rw [cut]
      exact E.zero_mem
    exact hu k ⟨i,m⟩

end Q122
#print axioms Q122.split_basis
#print axioms Q122.grass_through

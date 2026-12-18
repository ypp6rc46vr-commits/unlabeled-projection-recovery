import Check119.Spin51Step
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}


def sample (S : Sec) : D →ₗ[ℝ] Module.Dual ℝ S where
  toFun d :=
    { toFun x := x.val d
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_add' _ _ := LinearMap.ext (fun x => x.val.map_add _ _)
  map_smul' _ _ := LinearMap.ext (fun x => x.val.map_smul _ _)

def fixed (S : Sec) : Set ℝ := {x | ∀ d, sample S d = 0 → d x = 0}

theorem invZero {d : D} {x : ℝ} (z : d x = 0) : d x⁻¹=0 := by
  by_cases h : x=0
  · rw [h,inv_zero,map_zero]
  have p := d.leibniz x x⁻¹
  rw [mul_inv_cancel₀ h,d.map_one_eq_zero,z,smul_zero,add_zero,smul_eq_mul] at p
  exact (mul_eq_zero.mp p.symm).resolve_left h

theorem adjoinZero (S : Sec) {d : D} (z : sample S d=0)
    {x : ℝ} (mem : x ∈ IntermediateField.adjoin ℚ (fixed S)) : d x=0 := by
  refine IntermediateField.adjoin_induction ℚ (s:=fixed S) (p:=fun y _ => d y=0)
    (fun _ h => h _ z) (fun q => ?_) (fun _ _ _ _ a b => ?_)
    (fun _ _ h => invZero h) (fun _ _ _ _ a b => ?_) mem
  · change d (q:ℝ)=0;rw [Rat.cast_def,div_eq_mul_inv,Derivation.leibniz,
      invZero (d.map_natCast _),d.map_intCast,smul_zero,smul_zero,zero_add]
  · dsimp only;rw [map_add,a,b,zero_add]
  dsimp only;rw [Derivation.leibniz,a,b,smul_zero,smul_zero,zero_add]

theorem dualBound {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {x : Fin (n+1) → ℝ} (ind : AlgebraicIndependent ℚ x) (T : D →ₗ[ℝ] Module.Dual ℝ U)
    (kill : ∀ d,T d=0 → ∀ i,d (x i)=0) : n+1 ≤ finrank ℝ U := by
  have h := M122Pre.count ind T kill
  rwa [Fintype.card_fin,Subspace.dual_finrank_eq] at h

theorem degree (S : Sec) [FiniteDimensional ℝ S] (small : finrank ℝ S ≤ n) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (fixed S)) ≤ (n:Cardinal) := by
  let K := IntermediateField.adjoin ℚ (fixed S)
  obtain ⟨ι,x,t⟩ := exists_isTranscendenceBasis' ℚ K
  change Algebra.trdeg ℚ K ≤ (n:Cardinal)
  rw [←t.cardinalMk_eq_trdeg]
  by_contra! h
  have has : Cardinal.mk (Fin (n+1)) ≤ Cardinal.mk ι := by
    rw [Cardinal.mk_fin,Nat.cast_add,Nat.cast_one,←Cardinal.succ_natCast,Order.succ_le_iff]
    exact h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp has
  have independent := (t.1.map' (f:=K.val) Subtype.val_injective).comp e e.injective
  have q := dualBound (U:=S) independent (sample S) (fun _ z i => adjoinZero S z (x (e i)).property)
  omega

theorem leftZero (iso : O ≤ perp O) {x : Dom} (hx : x ∈ O) (h : x.1 = 0) : x = 0 := by
  have z : ∑ i,x.2 i*x.2 i = 0 := by simpa [form,h] using iso hx _ hx
  have u (i) : x.2 i = 0 := by
    have t : x.2 i * x.2 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x.2 j))).mp z i (Finset.mem_univ _)
    exact mul_self_eq_zero.mp t
  exact Prod.ext h (funext u)

theorem leftRange (iso : O ≤ perp O) (size : count O = 5) (v : Coef 4) : ∃ x ∈ O,x.1=v := by
  let f := (LinearMap.fst ℝ (Coef 4) (Coef 4)).comp O.subtype
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    exact Subtype.ext (leftZero iso x.property e)
  have full : LinearMap.range f=⊤ := by
    apply eq_of_le_of_finrank_eq le_top
    rw [LinearMap.finrank_range_of_inj inj,finrank_top,show finrank ℝ O = 5 from size]
    simp [Coef]
  obtain ⟨x,h⟩ := LinearMap.range_eq_top.mp full v
  exact ⟨x,x.property,h⟩

end
end Spin51
#print axioms Spin51.invZero
#print axioms Spin51.adjoinZero
#print axioms Spin51.dualBound
#print axioms Spin51.degree
#print axioms Spin51.leftZero
#print axioms Spin51.leftRange

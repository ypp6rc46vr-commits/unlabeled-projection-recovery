import Check119.P50PermOrbit
import Check119.P50Perm
namespace P50Perm
open Finset Equiv Equiv.Perm Module P50
noncomputable section
variable {n : ℕ} (g h : P50.Perm n)

def joint : (Idx (g⁻¹*h) → ℝ) →ₗ[ℝ] Pair n where
  toFun f := emb g (f ∘ idx (g⁻¹*h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem joint_inj : Function.Injective (joint g h) := by
  intro f k e
  funext z
  obtain ⟨i,rfl⟩ := idx_surj (g⁻¹*h) z
  exact congrArg (fun x : Pair n => x.1 i) e

theorem joint_range : LinearMap.range (joint g h) = L g ⊓ L h := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨⟨f ∘ idx (g⁻¹*h),rfl⟩,(graph h _).mpr ?_⟩
    intro i
    exact congrArg f (idx_apply (g⁻¹*h) i).symm
  intro hx
  have a := (graph g x).mp hx.1
  have b := (graph h x).mp hx.2
  have inv (i) : x.1 ((g⁻¹*h) i) = x.1 i := by
    rw [a,b i,mul_apply,g.apply_inv_self]
  obtain ⟨s,hs⟩ := (idx_surj (g⁻¹*h)).hasRightInverse
  have eq : (x.1 ∘ s) ∘ idx (g⁻¹*h) = x.1 := funext fun i => idx_const _ _ inv (hs _)
  refine ⟨x.1 ∘ s,?_⟩
  change emb g ((x.1 ∘ s) ∘ idx (g⁻¹*h)) = x
  rw [eq]
  refine Prod.ext rfl ?_
  funext j
  simpa [emb] using a (g.symm j)

theorem dim_joint :
    finrank ℝ (L g ⊓ L h : Submodule ℝ (Pair n)) =
      (g⁻¹*h).cycleType.card + (fixes (g⁻¹*h)).card := by
  rw [←joint_range,LinearMap.finrank_range_of_inj (joint_inj g h),finrank_pi,idx_card]

theorem disjoint_formula (dis : ∀ i, g i ≠ h i) :
    let t := finrank ℝ (L g ⊓ L h : Submodule ℝ (Pair n))
    2*t ≤ n+1 ∧ sign (g⁻¹*h) = (-1:ℤˣ)^(n+1+t) := by
  have e : fixes (g⁻¹*h) = ∅ := by
    ext i
    simp [fixes,inv_eq_iff_eq,(dis i).symm]
  have u : (g⁻¹*h).support = univ := by
    ext i
    simp [inv_eq_iff_eq,(dis i).symm]
  have sum : (g⁻¹*h).cycleType.sum = n+1 := by rw [sum_cycleType,u,card_univ,Fintype.card_fin]
  have z := double_le (g⁻¹*h).cycleType (fun _ v => two_le_of_mem_cycleType v)
  dsimp only
  rw [dim_joint,e,card_empty,add_zero,sign_of_cycleType,sum]
  exact ⟨by omega,rfl⟩

theorem dim_five (s t : P50.Perm 4) :
    finrank ℝ (L s ⊓ L t : Submodule ℝ (Pair 4)) = cycles (s⁻¹*t) := dim_joint s t

theorem disjoint_five (s t : P50.Perm 4) (dis : ∀ i, s i ≠ t i) :
    let k := finrank ℝ (L s ⊓ L t : Submodule ℝ (Pair 4))
    k ≤ 2 ∧ (k = 2 → sign (s⁻¹*t) = -1) := by
  obtain ⟨q,w⟩ := disjoint_formula s t dis
  exact ⟨by omega,fun e => by rw [w,e];decide⟩

theorem impossible_dim {I : Type} [Fintype I] (σ : I → P50.Perm 4) {d : ℕ}
    (hd : 1 ≤ d) (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (size : 3*d-2 ≤ Fintype.card I)
    (pair : ∀ i j, i≠j → 3 ≤ finrank ℝ (L (σ i) ⊓ L (σ j) : Submodule ℝ (Pair 4))) :
    False := by
  apply impossible_distinct σ hd edge size
  intro i j ne
  rw [←dim_five]
  exact pair i j ne

end
end P50Perm
#print axioms P50Perm.joint_inj
#print axioms P50Perm.joint_range
#print axioms P50Perm.dim_joint
#print axioms P50Perm.disjoint_formula
#print axioms P50Perm.dim_five
#print axioms P50Perm.disjoint_five
#print axioms P50Perm.impossible_dim

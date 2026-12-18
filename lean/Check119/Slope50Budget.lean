import Mathlib.RingTheory.Finiteness.Prod
import Check119.Slope50Charge
set_option synthInstance.maxSize 4096
noncomputable section
namespace Slope50
open Module Submodule P50
variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}
theorem all_subspaces (x : J → Vec d) (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (A : I → Set (Vec d)) (inc : ∀ i,A i ⊆ span ℚ (Set.range x))
    (z : ∀ i,∀ y ∈ A i, y ⬝ᵥ (fun j => v (i,j)) = 0) (H : sub d) :
    let r := finrank ℝ (span ℝ (Set.range x))
    (∑ i,finrank ℝ (span ℝ (A i) ⊓ H : sub d)) ≤ (Fintype.card J-r)*r+finrank ℝ H*d := by
  obtain ⟨p,hp⟩ := pinv (frame x)
  let L : D →ₗ[ℝ] H →ₗ[ℝ] Vec d :=
    { toFun := fun a => ((moving x a).comp p).domRestrict H
      map_add' := fun a b => by ext y j;change moving x (a+b) (p y.val) j = _;rw [map_add];rfl
      map_smul' := fun r a => by ext y j;change moving x (r • a) (p y.val) j = _;rw [map_smul];rfl }
  let W := fun i => span ℝ (A i) ⊓ H
  have kill (a : D) (e : ((residual x).prod L) a = 0) : observe v W a = 0 := by
    have h : residual x a = 0 := congrArg Prod.fst e
    have l : L a = 0 := congrArg Prod.snd e
    funext i;ext y
    exact silent a (fun j => v (i,j)) ((moving x a).comp p) (A i) (z i)
      (fun y hy => factor x a h p hp y (inc i hy)) y.val y.property.1
      (DFunLike.congr_fun l ⟨y.val,y.property.2⟩)
  have h := Slope50.bound (B := (LinearMap.ker (frame x) →ₗ[ℝ] LinearMap.range (frame x)) × (H →ₗ[ℝ] Vec d)) (observe v W) ((residual x).prod L) (full v hv W) kill
  have b := (frame x).finrank_range_add_finrank_ker
  rw [finrank_pi] at b
  have c : finrank ℝ (LinearMap.ker (frame x)) =
      Fintype.card J-finrank ℝ (LinearMap.range (frame x)) := by omega
  rw [finrank_pi_fintype,finrank_prod,finrank_linearMap,finrank_linearMap,c] at h
  unfold frame at h
  rw [Fintype.range_linearCombination] at h
  simpa only [W,Vec,finrank_pi,Fintype.card_fin,Dual,
    finrank_linearMap_self] using h

end Slope50
#print axioms Slope50.all_subspaces

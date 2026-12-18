import Check119.Slope50Generic
import Check119.Slope50Budget
noncomputable section
namespace Slope50
open Module Submodule P50
variable {I J : Type} [Fintype I] {r a : ℕ}

def freeze (c : J → ℝ) := LinearMap.ker (M122Jac.effects c)
def tilt (u : I → Vec r) (p : Vec r →ₗ[ℝ] I → ℝ) :
    D →ₗ[ℝ] (LinearMap.range (frame u) →ₗ[ℝ] Vec r ⧸ LinearMap.range (frame u)) :=
  let H := LinearMap.range (frame u)
  { toFun := fun b => H.mkQ.comp ((moving u b).comp (p.comp H.subtype))
    map_add' := fun b c => by
      ext y;change H.mkQ (moving u (b+c) (p y.val)) = _
      rw [map_add,LinearMap.add_apply,map_add];rfl
    map_smul' := fun z b => by
      ext y;change H.mkQ (moving u (z • b) (p y.val)) = _
      rw [map_smul,LinearMap.smul_apply,map_smul];rfl }

theorem stationary (u : I → Vec r) (p : Vec r →ₗ[ℝ] I → ℝ)
    (hp : ∀ z,frame u (p (frame u z)) = frame u z)
    (b : D) (z : tilt u p b = 0) (i : I) : delta b (u i) ∈ LinearMap.range (frame u) := by
  classical
  let w : I → ℝ := Pi.single i 1
  let H := LinearMap.range (frame u)
  have h : H.mkQ (moving u b (p (frame u w))) = 0 :=
    DFunLike.congr_fun z ((frame u).rangeRestrict w)
  have m : moving u b (p (frame u w)) ∈ H := Submodule.Quotient.mk_eq_zero _ |>.mp h
  have e := stays u b (show frame u (w-p (frame u w)) = 0 by rw [map_sub,hp,sub_self])
  rw [map_sub] at e
  have eq : moving u b w = delta b (u i) := by
    change Fintype.linearCombination ℝ _ (Pi.single i 1) = _
    rw [Fintype.linearCombination_apply_single,one_smul];rfl
  rw [←eq,←sub_add_cancel (moving u b w) (moving u b (p (frame u w)))]
  exact H.add_mem e m

def columns (u : I → Vec r) (t : Fin a → I → ℝ) (c : J → ℝ) :
    freeze c →ₗ[ℝ] Fin a → LinearMap.range (frame u) :=
  LinearMap.pi (fun j => ((frame u).rangeRestrict.comp (M122Jac.effects (t j))).domRestrict (freeze c))

theorem full_col (u : I → Vec r) (t : Fin a → I → ℝ) (c : J → ℝ)
    (free : Free (fun z : Fin a × I => t z.1 z.2) c) :
    Function.Surjective (columns u t c) := by
  intro f
  choose y h using fun j => (f j).property
  obtain ⟨b,k,g⟩ := free (fun z => y z.1 z.2)
  refine ⟨⟨b,show M122Jac.effects c b = 0 from funext k⟩,?_⟩
  funext j
  apply Subtype.ext
  change frame u (fun i => b (t j i)) = (f j).val
  rw [show (fun i => b (t j i)) = y j from funext (fun i => g (j,i)),h]

end Slope50
#print axioms Slope50.stationary
#print axioms Slope50.full_col

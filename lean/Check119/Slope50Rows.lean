import Check119.Slope50Diff
noncomputable section
namespace Slope50
open Module Submodule P50
variable {I : Type} {d : ℕ}
abbrev sub (d : ℕ) := Submodule ℝ (Vec d)

def dot (x : Vec d) : Module.Dual ℝ (Vec d) := dotProductBilin ℝ ℝ x

theorem dot_surj (H : sub d) (f : Module.Dual ℝ H) :
    ∃ x : Vec d, ∀ y : H,dot x y.val = f y := by
  obtain ⟨p,hp⟩ := H.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  let g := f.comp p
  refine ⟨fun i => g (Pi.single i 1),fun y => ?_⟩
  have h (z : Vec d) : dot (fun i => g (Pi.single i 1)) z = g z := by
    change ∑ i,g (Pi.single i 1)*z i = g z
    conv_rhs => rw [pi_eq_sum_univ z,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,←smul_eq_mul,←map_smul]
    congr 1
    ext j;by_cases h : i=j
    · subst j;simp
    · simp [h]
  rw [h]
  exact congrArg f (DFunLike.congr_fun hp y)

def observe (v : I × Fin d → ℝ) (H : I → sub d) : D →ₗ[ℝ] ∀ i, Module.Dual ℝ (H i) where
  toFun a := fun i => (dot (fun j => a (v (i,j)))).comp (H i).subtype
  map_add' a b := by
    funext i;ext y
    change (fun j => a (v (i,j)) + b (v (i,j))) ⬝ᵥ y.val = _
    exact add_dotProduct (fun j => a (v (i,j))) (fun j => b (v (i,j))) y.val
  map_smul' r a := by
    funext i;ext y
    exact smul_dotProduct r (fun j => a (v (i,j))) y.val

theorem full (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v) (H : I → sub d) :
    Function.Surjective (observe v H) := by
  intro f
  choose x h using fun i => dot_surj (H i) (f i)
  obtain ⟨a,ha⟩ := M122Jac.prescribed hv (fun p => x p.1 p.2)
  refine ⟨a,?_⟩
  funext i;ext y
  change dot (fun j => a (v (i,j))) y.val = f i y
  simp only [ha,h]

theorem zero (a : D) (x v : Vec d) (h : x ⬝ᵥ v = 0) :
    dot (delta a x) v + dot (delta a v) x = 0 := by
  change delta a x ⬝ᵥ v + delta a v ⬝ᵥ x = 0
  rw [dotProduct_comm (delta a x),dotProduct_comm (delta a v),add_comm]
  have k := congrArg a h
  simp only [dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,map_zero] at k
  exact k

end Slope50
#print axioms Slope50.dot_surj
#print axioms Slope50.full
#print axioms Slope50.zero

import Check119.Flag50First
import Check119.M122JacEnd

noncomputable section
namespace Slope50
open Module Submodule P50
abbrev D := Derivation ℤ ℝ ℝ
variable {I J : Type} [Fintype J] {d : ℕ}

def delta (a : D) (x : Vec d) := fun i => a (x i)
def frame (x : J → Vec d) := Fintype.linearCombination ℝ x
def moving (x : J → Vec d) : D →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] Vec d where
  toFun a := frame (delta a ∘ x)
  map_add' a b := by
    ext c i
    simp [frame,Fintype.linearCombination_apply,delta,Finset.sum_apply,mul_add,
      Finset.sum_add_distrib]
  map_smul' r a := by
    ext c i
    simp [frame,Fintype.linearCombination_apply,delta,Finset.sum_apply,Finset.mul_sum,
      mul_left_comm r]

theorem product (x : J → Vec d) (a : D) (c : J → ℝ) :
    delta a (frame x c) = moving x a c + frame x (a ∘ c) := by
  funext i
  simp only [delta,frame,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    map_sum,Derivation.leibniz,Finset.sum_add_distrib,Pi.add_apply,moving,LinearMap.coe_mk,
    AddHom.coe_mk,Function.comp_apply]
  simp only [mul_comm]

theorem stays (x : J → Vec d) (a : D) {c : J → ℝ} (h : frame x c = 0) :
    moving x a c ∈ LinearMap.range (frame x) := by
  have e := product x a c
  rw [h,show delta a (0 : Vec d) = 0 by ext;simp [delta]] at e
  exact ⟨-(a ∘ c),by rw [map_neg];exact (eq_neg_of_add_eq_zero_left e.symm).symm⟩

theorem pinv {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (f : U →ₗ[ℝ] V) : ∃ s : V →ₗ[ℝ] U, ∀ u, f (s (f u)) = f u := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,u,rfl⟩;exact ⟨u,rfl⟩))
  obtain ⟨p,hp⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LinearMap.range f).subtype_injective)
  refine ⟨g.comp p,fun u => ?_⟩
  have e : p (f u) = f.rangeRestrict u := DFunLike.congr_fun hp (f.rangeRestrict u)
  rw [LinearMap.comp_apply,e]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict u))

theorem bound {A B V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]
    [Module ℝ A] [Module ℝ B] [Module ℝ V] [FiniteDimensional ℝ B]
    (p : V →ₗ[ℝ] A) (q : V →ₗ[ℝ] B) (sp : Function.Surjective p)
    (kill : ∀ a, q a = 0 → p a = 0) : finrank ℝ A ≤ finrank ℝ B := by
  obtain ⟨g,hg⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sp)
  apply LinearMap.finrank_le_finrank_of_injective (f:=q.comp g)
  intro u w e
  apply sub_eq_zero.mp
  have z : q (g (u-w)) = 0 := show (q.comp g) (u-w) = 0 by rw [map_sub,e,sub_self]
  exact (DFunLike.congr_fun hg (u-w)).symm.trans (kill _ z)
end Slope50
#print axioms Slope50.stays
#print axioms Slope50.pinv
#print axioms Slope50.bound

import Check119.Iso51Base
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Iso51
open F51 P50 Module Submodule
noncomputable section
def duality : Dom →ₗ[ℝ] Module.Dual ℝ Dom where
  toFun x :=
    { toFun := form x
      map_add' := form_add_right x
      map_smul' := fun c y => form_smul_right c x y }
  map_add' x y := LinearMap.ext (fun z => form_add_left x y z)
  map_smul' c x := LinearMap.ext (fun z => form_smul_left c x z)

theorem inject : Function.Injective duality := by
  intro x y h
  have eq (z) : form x z=form y z := DFunLike.congr_fun h z
  apply Prod.ext
  · funext i
    simpa [form,F51.one,Pi.single_apply] using eq (F51.one i,0)
  funext i
  simpa [form,F51.one,Pi.single_apply] using eq (0,F51.one i)

theorem dim_dom : finrank ℝ Dom = 10 := by simp [Dom,Pair,Coef,finrank_prod]

theorem perp_dim (A : Sub) : count (perp A)+count A=10 := by
  have e : LinearMap.range duality=⊤ := by
    apply eq_of_le_of_finrank_eq le_top
    rw [LinearMap.finrank_range_of_inj inject,finrank_top,Subspace.dual_finrank_eq]
  have u : (perp A).map duality = A.dualAnnihilator := by
    ext f
    obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp e f
    rw [mem_dualAnnihilator]
    constructor
    · rintro ⟨y,hy,e⟩
      obtain rfl := inject e
      exact hy
    exact fun h => ⟨x,h,rfl⟩
  have q := (equivMapOfInjective duality inject (perp A)).finrank_eq
  rw [u] at q
  unfold count
  rw [q,add_comm,Subspace.finrank_add_finrank_dualAnnihilator_eq,dim_dom]

theorem perp_gen {E : FieldQ} {A : Sub} (a : Gen E A) : Gen E (perp A) := by
  obtain ⟨b,h⟩ := a.basis
  let f : R E →ₗ[E] (Fin (finrank ℝ A) → E) :=
    { toFun := fun x i => ⟨form x.val (b i).val,form_mem x.property (h i)⟩
      map_add' := fun x y => funext fun i => Subtype.ext (form_add_left _ _ _)
      map_smul' := fun c x => funext fun i => Subtype.ext (form_smul_left c.val _ _) }
  let D := (LinearMap.ker f).map (R E).subtype
  have sub : D ≤ R E := by rintro x ⟨y,_,rfl⟩;exact y.property
  have le : realify D ≤ perp A := by
    apply span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    have z : (duality y.val).comp A.subtype = 0 := by
      apply b.ext
      intro i
      exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hy) i)
    intro x hx
    exact DFunLike.congr_fun z (⟨x,hx⟩ : A)
  refine ⟨D,sub,eq_of_le_of_finrank_le le ?_⟩
  have k : finrank E (LinearMap.ker f)=finrank E D :=
    (equivMapOfInjective _ (R E).subtype_injective (LinearMap.ker f)).finrank_eq
  have l : finrank E (LinearMap.range f) ≤ finrank ℝ A :=
    (finrank_le _).trans (by rw [finrank_pi,Fintype.card_fin])
  have p := f.finrank_range_add_finrank_ker
  have r := exact_dim (good E) (le_refl (R E))
  rw [R_top,finrank_top,dim_dom] at r
  change finrank ℝ (perp A) ≤ finrank ℝ (realify D)
  rw [exact_dim (good E) sub]
  have m := perp_dim A
  unfold count at m
  omega
end
end Iso51

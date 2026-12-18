import Check119.Seven53Base
import Check119.P50PermDim
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace AxisFive53
open Seven53 P50 Module Submodule Algebra
noncomputable section
variable {A B D M : Sub} {E : FieldQ} {t k : ℕ}

def form (x y : Dom) := (∑ i,x.1 i*y.1 i) - ∑ i,x.2 i*y.2 i

theorem form_comm (x y : Dom) : form x y=form y x := by simp [form,mul_comm]
@[simp]
theorem form_zero_left (y : Dom) : form 0 y=0 := by simp [form]
@[simp]
theorem form_zero_right (x : Dom) : form x 0=0 := by simp [form]
theorem form_add_left (x y z : Dom) : form (x+y) z=form x z+form y z := by
  simp [form,add_mul,Finset.sum_add_distrib];ring
theorem form_add_right (x y z : Dom) : form x (y+z)=form x y+form x z := by
  rw [form_comm,form_add_left,form_comm y,form_comm z]
theorem form_smul_left (a : ℝ) (x y : Dom) : form (a • x) y=a*form x y := by
  simp [form,mul_assoc,←Finset.mul_sum,mul_sub]
theorem form_smul_right (a : ℝ) (x y : Dom) : form x (a • y)=a*form x y := by
  rw [form_comm,form_smul_left,form_comm y]
theorem form_mem {x y : Dom} (hx : x ∈ R E) (hy : y ∈ R E) : form x y ∈ E :=
  E.sub_mem (E.sum_mem fun i _ => E.mul_mem (hx i).1 (hy i).1)
    (E.sum_mem fun i _ => E.mul_mem (hx i).2 (hy i).2)

def perp (A : Sub) : Sub where
  carrier := {x | ∀ y ∈ A, form x y=0}
  zero_mem' := fun _ _ => form_zero_left _
  add_mem' := fun hx hy z hz => by rw [form_add_left,hx z hz,hy z hz,add_zero]
  smul_mem' := fun a x hx y hy => by rw [form_smul_left,hx y hy,mul_zero]

theorem mem_perp {x : Dom} : x ∈ perp A ↔ ∀ y ∈ A, form x y=0 := Iff.rfl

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
    simpa [form,Seven53.one,Pi.single_apply] using eq (Seven53.one i,0)
  funext i
  simpa [form,Seven53.one,Pi.single_apply] using eq (0,Seven53.one i)

theorem dim_dom : finrank ℝ Dom = 14 := by simp [Dom,Pair,Coef,finrank_prod]

theorem perp_dim (A : Sub) : count (perp A)+count A=14 := by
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
end AxisFive53
#print axioms AxisFive53.form_comm
#print axioms AxisFive53.form_zero_left
#print axioms AxisFive53.form_zero_right
#print axioms AxisFive53.form_add_left
#print axioms AxisFive53.form_add_right
#print axioms AxisFive53.form_smul_left
#print axioms AxisFive53.form_smul_right
#print axioms AxisFive53.form_mem
#print axioms AxisFive53.mem_perp
#print axioms AxisFive53.inject
#print axioms AxisFive53.dim_dom
#print axioms AxisFive53.perp_dim
#print axioms AxisFive53.perp_gen

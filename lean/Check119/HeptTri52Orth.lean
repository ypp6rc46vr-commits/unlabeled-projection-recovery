import Check119.HeptTri52Base
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
namespace HeptTri52
open Hept52 P50 Module Submodule Algebra
noncomputable section
variable {A B C H D : Hept52.Sub}

def pair (x y : Dom) := (∑ i,x.1 i*y.1 i) - ∑ i,x.2 i*y.2 i

def duality : Dom →ₗ[ℝ] Module.Dual ℝ Dom where
  toFun x :=
    { toFun := pair x
      map_add' := fun y z => by simp [pair,mul_add,Finset.sum_add_distrib];ring
      map_smul' := fun c y => by
        simp [pair,Finset.mul_sum,mul_sub]
        congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring }
  map_add' x y := LinearMap.ext (fun z => by
    change pair (x+y) z=pair x z+pair y z
    simp [pair,add_mul,Finset.sum_add_distrib];ring)
  map_smul' c x := LinearMap.ext (fun z => by
    change pair (c • x) z=c*pair x z
    simp [pair,mul_assoc,←Finset.mul_sum,mul_sub])

theorem inject : Function.Injective duality := by
  intro x y h
  have eq (z) : pair x z=pair y z := DFunLike.congr_fun h z
  apply Prod.ext
  · funext i
    simpa [pair,Hept52.one,Pi.single_apply] using eq (Hept52.one i,0)
  funext i
  simpa [pair,Hept52.one,Pi.single_apply] using eq (0,Hept52.one i)

theorem test (x : Dom) (g : Perm 6) : (∀ y ∈ L g,pair x y=0) ↔ x ∈ L g := by
  constructor
  · intro h
    apply (graph g _).mpr
    intro i
    have l : (Hept52.one i,Hept52.one (g i)) ∈ L g := by
      apply (graph g _).mpr
      intro j
      simp [Hept52.one,Pi.single_apply]
    simpa [pair,Hept52.one,Pi.single_apply,sub_eq_zero] using h _ l
  intro m y n
  apply sub_eq_zero.mpr
  rw [←Equiv.sum_comp g (fun i => x.2 i*y.2 i)]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ((graph g x).mp m i) ((graph g y).mp n i)

theorem orth (g h l : Perm 6) :
    count (L g ⊔ L h ⊔ L l) + count (L g ⊓ L h ⊓ L l)=14 := by
  have e : LinearMap.range duality=⊤ := by
    apply eq_of_le_of_finrank_eq le_top
    rw [LinearMap.finrank_range_of_inj inject,finrank_top,Subspace.dual_finrank_eq]
  let U : Hept52.Sub := L g ⊔ L h ⊔ L l
  let V : Hept52.Sub := L g ⊓ L h ⊓ L l
  have eq : V.map duality=U.dualAnnihilator := by
    ext f
    obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp e f
    rw [mem_dualAnnihilator]
    constructor
    · rintro ⟨z,hz,m⟩
      obtain rfl := inject m
      intro y hy
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hy
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp ha
      rw [map_add,map_add]
      change pair z u+pair z v+pair z b=0
      rw [(test _ g).mpr hz.1.1 _ hu,(test _ h).mpr hz.1.2 _ hv,(test _ l).mpr hz.2 _ hb,add_zero,add_zero]
    intro m
    refine ⟨x,⟨⟨(test _ g).mp ?_,(test _ h).mp ?_⟩,(test _ l).mp ?_⟩,rfl⟩
    · exact fun _ a => m _ (mem_sup_left (mem_sup_left a))
    · exact fun _ a => m _ (mem_sup_left (mem_sup_right a))
    exact fun _ a => m _ (mem_sup_right a)
  have q := (equivMapOfInjective duality inject V).finrank_eq
  rw [eq] at q
  change finrank ℝ U + finrank ℝ V=14
  rw [q,Subspace.finrank_add_finrank_dualAnnihilator_eq]
  simp [Dom,Pair,Coef,finrank_prod]

end
end HeptTri52
#print axioms HeptTri52.inject
#print axioms HeptTri52.test
#print axioms HeptTri52.orth

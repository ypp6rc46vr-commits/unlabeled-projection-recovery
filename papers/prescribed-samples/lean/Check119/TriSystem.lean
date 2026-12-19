import Check119.TriGenericAE
import Check119.TriPair
namespace Tri119
open TriGeneric119
variable {I : Type} {d : ℕ}
abbrev Table (I : Type) (d : ℕ) := I × Fin d → ℝ
def proj {X : Type} [AddCommMonoid X] [Module ℝ X] (v : Table I d) (x : Fin d → X) (i : I) : X :=
  ∑ k, v (i,k) • x k

theorem all_typical {T J : Type} [Fintype T] [Finite J] {p : J → (T → ℝ) → Prop}
    (h : ∀ j, Typical {v | p j v}) : Typical {v | ∀ j,p j v} :=
  (Typical.iInter h).mono (fun _ hv => Set.mem_iInter.mp hv)

section
variable {X R : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [Fintype I] [Fintype R]

theorem transfer (L : I → R → X →ₗ[ℝ] ℝ)
    (h : ∃ w : I → Fin d → ℝ, ∀ x : Fin d → X, (∀ i r, L i r (∑ k, w i k • x k) = 0) → ∀ k, x k = 0) :
    Typical {v : Table I d | ∀ x : Fin d → X, (∀ i r, L i r (proj v x i) = 0) → ∀ k, x k = 0} := by
  let e := (Module.finBasis ℝ (Fin d → X)).equivFun.symm
  let A : Table I d →ₗ[ℝ] (_ → ℝ) →ₗ[ℝ] (I × R → ℝ) :=
    { toFun := fun v => {
        toFun := fun z t => L t.1 t.2 (proj v (e z) t.1)
        map_add' := by intro x y;ext t;simp [proj,smul_add,Finset.sum_add_distrib]
        map_smul' := by
          intro c x;ext t
          simp only [proj,map_smul,Pi.smul_apply,RingHom.id_apply]
          simp_rw [smul_comm (v _) c,←Finset.smul_sum,map_smul] }
      map_add' := by intro v w;ext x t;simp [proj,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro c v;apply LinearMap.ext; intro x;funext t
        simp only [LinearMap.coe_mk,AddHom.coe_mk,proj,Pi.smul_apply,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,
          mul_smul,←Finset.smul_sum,map_smul] }
  obtain ⟨w,hw⟩ := h
  have t : Good A (Function.uncurry w) := by
    intro z a c
    have hz := hw (e z) (fun i r => a (i,r))
    have g : e z = 0 := funext hz
    rw [show z=0 from e.injective (by rw [g,map_zero])]
    rfl
  apply (typical A _ t).mono
  intro v hv x hx k
  obtain ⟨z,rfl⟩ := e.surjective x
  have g : z = 0 := funext (hv z (fun a => hx a.1 a.2))
  rw [g,map_zero];rfl
end
end Tri119
#print axioms Tri119.transfer

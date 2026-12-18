import Check119.Flag50Model
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.CosetCover

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 500000
noncomputable section
namespace Three52
open P50 Flag50 Tri119
variable {I : Type} {d n : ℕ}

def fixed (K : Type) [Field K] [Algebra K ℝ] (X Y : Fin n → Vec d) (p : Equiv.Perm (Fin n)) :
    Submodule K (Module.Dual K ℝ) where
  carrier := {f | ∀ i j,f (X i j) = f (Y (p i) j)}
  zero_mem' := by intros i j;rfl
  add_mem' := by intros f g hf hg i j;rw [LinearMap.add_apply,LinearMap.add_apply,hf i j,hg i j]
  smul_mem' := by intros c f hf i j;rw [LinearMap.smul_apply,LinearMap.smul_apply,hf i j]

theorem combine (K : Type) [Field K] [Algebra K ℝ] [Infinite K] (X Y : Fin n → Vec d)
    (h : ∀ f : Module.Dual K ℝ,Same (fun i => f ∘ X i) (fun i => f ∘ Y i)) : Same X Y := by
  have cover : ⋃ p, (fixed K X Y p : Set (Module.Dual K ℝ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨p,hp⟩ := h f
    exact Set.mem_iUnion.mpr ⟨p,fun i j => congrFun (hp i) j⟩
  obtain ⟨p,hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p:=fixed K X Y) cover
  refine ⟨p,fun i => funext (fun j => sub_eq_zero.mp ?_)⟩
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have m : f ∈ fixed K X Y p := by rw [hp];trivial
  exact (map_sub f _ _).trans (sub_eq_zero.mpr (m i j))

open MvPolynomial in
theorem exchange {F : Type} [Field F] [Algebra F ℝ] {v w : I → ℝ} (hv : AlgebraicIndependent F v) (hw : AlgebraicIndependent F w) :
    ∃ K : IntermediateField F ℝ, ∃ φ : K →+* ℝ, ∃ a : I → K,
      (∀ i,(a i : ℝ) = v i) ∧ ∀ i,φ (a i) = w i := by
  let K := IntermediateField.adjoin F (Set.range v)
  let L := IntermediateField.adjoin F (Set.range w)
  let z := fun i => algebraMap (MvPolynomial I F) (FractionRing (MvPolynomial I F)) (X i)
  let e := hv.aevalEquivField.toRingEquiv.symm.trans hw.aevalEquivField.toRingEquiv
  refine ⟨K,L.val.toRingHom.comp e.toRingHom,fun i => hv.aevalEquivField (z i),?_,?_⟩
  · intro i
    exact (hv.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X _ _)
  intro i
  change (hw.aevalEquivField (hv.aevalEquivField.symm (hv.aevalEquivField (z i))) : ℝ) = _
  rw [AlgEquiv.symm_apply_apply]
  exact (hw.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X _ _)

theorem transfer {v w : I × Fin d → ℝ}
    (hv : AlgebraicIndependent ℚ v) (hw : AlgebraicIndependent ℚ w) (good : Recover n w) :
    Recover n v := by
  obtain ⟨K,φ,a,h,k⟩ := exchange hv hw
  intro X Y obs
  letI : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  apply combine K X Y
  intro f
  have comm (i : I) (x : Vec d) : proj w (φ ∘ f ∘ x) i = φ (f (proj v x i)) := by
    simp only [proj,Function.comp_apply,map_sum,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [←h (i,j),←k (i,j),show (a (i,j):ℝ)*x j = a (i,j) • x j from rfl,
      map_smul,smul_eq_mul,map_mul]
  have eq := good (fun i => φ ∘ f ∘ X i) (fun i => φ ∘ f ∘ Y i) (fun i => by
    obtain ⟨p,hp⟩ := obs i
    exact ⟨p,fun j => (comm i (X j)).trans ((congrArg (fun z => φ (f z)) (hp j)).trans
      (comm i (Y (p j))).symm)⟩)
  obtain ⟨p,hp⟩ := eq
  exact ⟨p,fun i => funext fun j => φ.injective (congrFun (hp i) j)⟩
end Three52
#print axioms Three52.combine
#print axioms Three52.exchange
#print axioms Three52.transfer

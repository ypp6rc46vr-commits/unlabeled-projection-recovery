import Check119.Slope50Rank
set_option synthInstance.maxSize 4096
noncomputable section
namespace Slope50
open Module Submodule P50
variable {I J : Type} [Fintype I] {r a : ℕ}
theorem dual_solve (t : Fin a → I → ℝ) (c : J → ℝ) (U : I → sub r)
    (hr : r ≤ a)
    (pack : ∀ H : sub r,(∑ i,finrank ℝ (U i ⊓ H : sub r)) ≤ (a-r)*finrank ℝ H)
    (free : Free (fun z : Fin a × I => t z.1 z.2) c)
    (fixed : ∀ b : freeze c,∀ i,∀ x ∈ U i,delta b.val x ∈ U i)
    (f : ∀ i,Module.Dual ℝ (U i)) :
    ∃ T : Fin a → Module.Dual ℝ (Vec r),∀ i,∀ x : U i, ∑ j,t j i*T j x.val = f i x := by
  classical
  let C := fun i => ↥(U i)
  let A : (∀ i,C i) →ₗ[ℝ] Fin a → Vec r :=
    LinearMap.pi (fun j => LinearMap.lsum ℝ C ℝ (fun i => t j i • (U i).subtype))
  have inj : LinearMap.ker A = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u h
    have z := solve_rank (fun i => (u i).val) t c U hr pack free
      (fun b i => fixed b i _ (u i).property) (fun j => by
        simpa only [A,LinearMap.pi_apply,LinearMap.lsum_apply,LinearMap.sum_apply,
          LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.smul_apply,Submodule.subtype_apply,
          Pi.zero_apply,frame,Fintype.linearCombination_apply] using congrFun h j)
    exact funext fun i => Subtype.ext (z i)
  obtain ⟨p,hp⟩ := A.exists_leftInverse_of_injective inj
  let F := LinearMap.lsum ℝ C ℝ f
  let E := LinearMap.lsum (M := ℝ) ℝ (fun _ : Fin a => Vec r) ℝ
  let T := E.symm (F.comp p)
  refine ⟨T,fun i x => ?_⟩
  have eq (j : Fin a) : A (Pi.single i x) j = t j i • x.val := by
    simp only [A,LinearMap.pi_apply,LinearMap.lsum_piSingle,LinearMap.smul_apply];rfl
  have e : E T (A (Pi.single i x)) = f i x := by
    let y : ∀ k,C k := Pi.single i x
    have hpy : p (A y) = y := DFunLike.congr_fun hp y
    rw [show E T = F.comp p from E.apply_symm_apply _,LinearMap.comp_apply,
      show p (A (Pi.single i x)) = Pi.single i x from hpy]
    exact LinearMap.lsum_piSingle ℝ C ℝ f i x
  simpa only [E,LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    eq,map_smul,smul_eq_mul] using e

def embed (T : Fin a → Module.Dual ℝ (Vec r)) : Vec r →ₗ[ℝ] Vec (r+a) where
  toFun x := Fin.append x (fun j => T j x)
  map_add' x y := by
    funext k
    refine Fin.addCases ?_ ?_ k <;> intro i <;> simp
  map_smul' t x := by
    funext k
    refine Fin.addCases ?_ ?_ k <;> intro i <;> simp

theorem graph (v : I × Fin (r+a) → ℝ) (c : J → ℝ) (U : I → sub r)
    (hr : r ≤ a)
    (pack : ∀ H : sub r,(∑ i,finrank ℝ (U i ⊓ H : sub r)) ≤ (a-r)*finrank ℝ H)
    (free : Free v c)
    (fixed : ∀ b : freeze c,∀ i,∀ x ∈ U i,delta b.val x ∈ U i) :
    ∃ g : Vec r →ₗ[ℝ] Vec (r+a),Function.Injective g ∧
      ∀ i,∀ x ∈ U i, (fun k => v (i,k)) ⬝ᵥ g x = 0 := by
  let e : Fin a × I → I × Fin (r+a) := fun p => (p.2,Fin.natAdd r p.1)
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp [e] at h;exact Prod.ext h.2 h.1
  let t := fun j i => v (i,Fin.natAdd r j)
  have fr : Free (fun z : Fin a × I => t z.1 z.2) c := by
    intro f
    obtain ⟨b,k,g⟩ := free (Function.extend e f 0)
    exact ⟨b,k,fun i => (g (e i)).trans (he.extend_apply f 0 i)⟩
  let l := fun i (j : Fin r) => v (i,j.castAdd a)
  obtain ⟨T,h⟩ := dual_solve t c U hr pack fr fixed (fun i => -((dot (l i)).comp (U i).subtype))
  refine ⟨embed T,?_,?_⟩
  · intro x y eq
    funext i
    simpa [embed] using congrFun eq (i.castAdd a)
  intro i x hx
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp only [embed,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right]
  exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp (h i ⟨x,hx⟩).symm)
end Slope50
#print axioms Slope50.dual_solve
#print axioms Slope50.graph

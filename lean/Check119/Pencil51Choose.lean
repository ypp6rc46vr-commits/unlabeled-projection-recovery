import Check119.Pencil51Force
set_option maxHeartbeats 950000
namespace Pencil51
noncomputable section
open P50 F51Plane Two122 Finset
variable {I : Type} [Fintype I] {V : I × Fin 3 → ℝ} {Z : H → Vec 3} {U : Submodule ℝ (Vec 3)}


theorem rayTrans {x y z : Vec 3} (p : Ray x y) (q : Ray y z) : Ray x z := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨a*b,mul_ne_zero ha hb,(mul_smul a b z).symm⟩

theorem rayInv {x y : Vec 3} (p : Ray x y) : Ray y x := by
  obtain ⟨a,ha,rfl⟩ := p
  exact ⟨a⁻¹,inv_ne_zero ha,(inv_smul_smul₀ ha y).symm⟩

theorem reorder (σ : Matching) : ∃ e : Equiv.Perm H,F51Plane.Even (σ ∘ e) 0 3 := by
  obtain ⟨i,j,n,h⟩ := even_pair σ
  let p := Equiv.swap 0 i
  let k := p.symm j
  have eq : p 0 = i := Equiv.swap_apply_left _ _
  have ne : 0 ≠ k := fun b => n (eq.symm.trans ((congrArg p b).trans (p.apply_symm_apply j)))
  refine ⟨(Equiv.swap 3 k).trans p,?_⟩
  unfold F51Plane.Even
  simp only [Function.comp_apply,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne
    (by decide : (0:H)≠3) ne,Equiv.swap_apply_left,eq,show p k=j from p.apply_symm_apply _]
  exact h

theorem selectRows (alg : AlgebraicIndependent ℚ V) (m : 7 ≤ Fintype.card I)
    (X Y : Side 4 3) (off : ∀ a b,X a ≠ Y b) (σ : I → P50.Perm 4)
    (z : ∀ i a,orth V i (diff X Y (σ i) a)=0)
    (dim : P50.dim X Y ≤ 2) :
    ∃ (W : H → Vec 3) (τ : Matching) (g : I → H),
    (∀ j,W j ≠ 0) ∧ (∀ j,W j ∈ hull X Y) ∧
    (∀ a b,a ≠ b → ¬ Ray (W a) (W b)) ∧ (∀ i,orth V i (W (g i))=0) ∧
    Free τ ∧ F51Plane.Even τ 0 3 ∧ (∀ i a,Ray (diff X Y (τ i) a) (W i)) := by
  let W (a:H) := X 0 - Y a
  have inside (a b : H) : X a - Y b ∈ hull X Y :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl (Set.mem_range_self _)))
      (Submodule.subset_span (Or.inr (Set.mem_range_self _)))
  have nz (a : H) : W a ≠ 0 := sub_ne_zero.mpr (off 0 a)
  have mem (a : H) : W a ∈ hull X Y := inside 0 a
  choose f unique using uniqueRow alg m dim nz mem (fun i => σ i 0) (fun i => z i 0)
  have ray (j a : H) : Ray (diff X Y (σ (f j)) a) (W j) :=
    forceRay dim nz mem (unique j) (sub_ne_zero.mpr (off a _)) (inside _ _) (z _ _)
  have free : Free (σ ∘ f) := by
    intro a j k h
    change σ (f j) a = σ (f k) a at h
    have p := ray j a
    unfold diff at p
    rw [h] at p
    by_contra n
    exact sep f unique n (rayTrans (rayInv p) (ray k a))
  obtain ⟨e,ev⟩ := reorder (σ ∘ f)
  refine ⟨W ∘ e,(σ ∘ f) ∘ e,fun i => e.symm (σ i 0),fun _ => nz _,fun _ => mem _,
    fun _ _ n => sep f unique (e.injective.ne n),?_,fun a => (free a).comp e.injective,ev,
    fun _ a => ray _ a⟩
  intro i
  rw [Function.comp_apply,e.apply_symm_apply]
  exact z i 0

end
end Pencil51
#print axioms Pencil51.rayTrans
#print axioms Pencil51.rayInv
#print axioms Pencil51.reorder
#print axioms Pencil51.selectRows

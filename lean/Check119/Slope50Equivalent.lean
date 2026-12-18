import Check119.Slope50Ambient
noncomputable section
namespace Slope50
open P50 Submodule Module Finset
variable {n s r : ℕ}

theorem center (X : Side s r) (c : Vec r) (h : ∑ i,X i = ((s+1:ℕ):ℝ) • c) :
    ∑ i, shift X c i = 0 := by
  unfold shift
  rw [sum_sub_distrib,h,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul ℝ,sub_self]

theorem from_original (n : ℕ) : original n ⊆ scores n := by
  rintro _ ⟨s,r,le,_,sr,X,Y,_,eq,off,_,w,h,rfl⟩
  have dr : finrank ℝ (⊤ : sub r) ≤ width n := by
    rw [finrank_top];simp [Vec,width];omega
  obtain ⟨L,M,hk⟩ := extend (⊤ : sub r) dr
  have inv (x) := hk x (by trivial)
  let c := (((s+1:ℕ):ℝ))⁻¹ • ∑ i,X i
  have e : ∑ i,X i = ((s+1:ℕ):ℝ) • c := by
    unfold c;rw [smul_inv_smul₀ (by positivity)]
  let P : Profile n s :=
    { le := le
      X := L ∘ shift X c
      Y := L ∘ shift Y c
      cx := by simp only [Function.comp_apply,←map_sum,center X c e,map_zero]
      cy := by simp only [Function.comp_apply,←map_sum,center Y c (eq.symm.trans e),map_zero]
      off := fun i j a => off i j (sub_left_inj.mp ((inv (X i-c)).symm.trans
        ((congrArg M a).trans (inv (Y j-c))))) }
  exact ⟨s,P,w,transport (transfer h c) L M (fun _ => inv _) (fun _ => inv _),rfl⟩

theorem to_original (n : ℕ) : scores n ⊆ original n := by
  rintro _ ⟨s,P,w,h,rfl⟩
  let X := shift P.X (P.X 0)
  let Y := shift P.Y (P.X 0)
  have eq : ∑ i,X i = ∑ i,Y i := by simp only [X,Y,shift,sum_sub_distrib,P.cx,P.cy]
  have off (i j) : X i ≠ Y j := fun e => P.off i j (sub_left_inj.mp e)
  let H := hull X Y
  let r := finrank ℝ H
  have m (i) : X i ∈ H := subset_span (Or.inl (Set.mem_range_self i))
  have k (i) : Y i ∈ H := subset_span (Or.inr (Set.mem_range_self i))
  have pos : 1 ≤ r := finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨X 0-Y 0,sub_mem (m 0) (k 0)⟩,fun e => off 0 0 (sub_eq_zero.mp (congrArg Subtype.val e))⟩
  obtain ⟨L,M,hk⟩ := extend H (le_refl r)
  have hx (i) := hk _ (m i)
  have hy (i) := hk _ (k i)
  refine ⟨s,r,P.le,pos,hull_rank P,L ∘ X,L ∘ Y,?_,?_,?_,fill rfl L M hk,w,
    transport (transfer (X:=P.X) (Y:=P.Y) h (P.X 0)) L M hx hy,rfl⟩
  · simp [X,shift]
  · simp only [Function.comp_apply,←map_sum,eq]
  exact fun i j e => off i j ((hx i).symm.trans ((congrArg M e).trans (hy j)))

theorem equivalent (n : ℕ) : original n = scores n :=
  Set.Subset.antisymm (from_original n) (to_original n)
end Slope50
#print axioms Slope50.equivalent

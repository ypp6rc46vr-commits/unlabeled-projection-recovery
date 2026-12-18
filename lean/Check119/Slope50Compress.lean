import Check119.Slope50Lower
noncomputable section
namespace Slope50
open Module P50 Flag50 Submodule
variable {n s r d : ℕ} {I : Type} {v : I × Fin d → ℝ}

theorem extend (H : sub d) (h : finrank ℝ H ≤ r) :
    ∃ L : Vec d →ₗ[ℝ] Vec r, ∃ M : Vec r →ₗ[ℝ] Vec d, ∀ x ∈ H, M (L x) = x := by
  obtain ⟨f,hf⟩ := H.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  let Z := Vec (r-finrank ℝ H)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show finrank ℝ (H × Z) = finrank ℝ (Vec r) by
      rw [finrank_prod];simp [Vec,Z,Nat.add_sub_of_le h])
  let L := e.toLinearMap.comp (f.prod (0 : Vec d →ₗ[ℝ] Z))
  let M := H.subtype.comp ((LinearMap.fst ℝ H Z).comp e.symm.toLinearMap)
  refine ⟨L,M,fun x hx => ?_⟩
  have q : f x = ⟨x,hx⟩ := DFunLike.congr_fun hf ⟨x,hx⟩
  simp [L,M,q]

theorem contract (X Y : Side s d) (g : Perm s) (L : Vec d →ₗ[ℝ] Vec r)
    (M : Vec r →ₗ[ℝ] Vec d)
    (hx : ∀ i,M (L (X i)) = X i) (hy : ∀ i,M (L (Y i)) = Y i) (W : sub r) :
    finrank ℝ (line (L ∘ X) (L ∘ Y) g ⊓ W : sub r) ≤ finrank ℝ (line X Y g ⊓ W.map M : sub d) := by
  have w (z : Vec r) (hz : z ∈ line (L ∘ X) (L ∘ Y) g) :
      M z ∈ line X Y g ∧ L (M z) = z := by
    unfold line at hz
    induction hz using Submodule.span_induction with
    | mem y h =>
      obtain ⟨i,rfl⟩ := h
      simp only [diff,Function.comp_apply,map_sub,hx,hy]
      exact ⟨subset_span (Set.mem_range_self (f:=diff X Y g) i),True.intro⟩
    | zero => simp
    | add x y _ _ a b => rw [map_add,map_add,a.2,b.2];exact ⟨add_mem a.1 b.1,rfl⟩
    | smul c x _ a => rw [map_smul,map_smul,a.2];exact ⟨smul_mem _ _ a.1,rfl⟩
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le L _)
  intro z hz
  exact ⟨M z,⟨(w z hz.1).1,⟨z,hz.2,rfl⟩⟩,(w z hz.1).2⟩

theorem compress (b : Bad v s) (le : s+1 ≤ n) :
    ∃ P : Profile n s, ∀ W : sub (width n), ∃ H : sub d,finrank ℝ H ≤ finrank ℝ W ∧
      ∀ i,finrank ℝ (spaces P (b.σ i) ⊓ W : sub (width n)) ≤ finrank ℝ (b.U i ⊓ H : sub d) := by
  obtain ⟨L,M,h⟩ := extend (span ℝ b.T) (b.rank.trans (show 2*s ≤ width n by unfold width;omega))
  have hk (j) := h _ (span_subset_span ℚ ℝ b.T (b.inside j))
  have hx (i) : M (L (b.X i))=b.X i := hk (.inl i)
  have hy (i) : M (L (b.Y i))=b.Y i := hk (.inr i)
  let P : Profile n s :=
    { le := le
      X := L ∘ b.X
      Y := L ∘ b.Y
      cx := by simp only [Function.comp_apply,←map_sum,b.cx,map_zero]
      cy := by simp only [Function.comp_apply,←map_sum,b.cy,map_zero]
      off := fun i j e => b.off i j ((hx i).symm.trans ((congrArg M e).trans (hy j))) }
  exact ⟨P,fun W => ⟨W.map M,Submodule.finrank_map_le M W,fun i => contract _ _ _ _ _ hx hy W⟩⟩
end Slope50
#print axioms Slope50.extend
#print axioms Slope50.contract
#print axioms Slope50.compress

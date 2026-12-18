import Check119.Spin51Field
set_option maxHeartbeats 1200000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}


theorem pay (self : perp O=O) (size : count O=5) (b : Budget O n) : Price O n := by
  obtain ⟨S,fs,dim,k⟩ := b
  let E := IntermediateField.adjoin ℚ (fixed S)
  refine ⟨E,?_,degree S dim⟩
  choose a h u using fun i => leftRange self.ge size (F51.one i)
  refine ⟨Set.range a,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ j
    refine ⟨by rw [u];exact F51.one_mem E _ _,IntermediateField.subset_adjoin ℚ (fixed S) ?_⟩
    intro d zero
    have inc : delta d (a i) ∈ O := self.le (by
      intro y hy
      exact DFunLike.congr_fun zero (⟨jet (a i) y,k _ (h i) _ hy⟩ : S))
    have z := leftZero self.ge inc (by
      ext l
      simp [delta,u,F51.one,Pi.single_apply,apply_ite,d.map_one_eq_zero])
    exact congrArg (fun p : Dom => p.2 j) z
  have le : span ℝ (Set.range a) ≤ O := span_le.mpr (by rintro _ ⟨i,rfl⟩;exact h i)
  refine le_antisymm le ?_
  intro x hx
  let f := LinearMap.fst ℝ (Coef 4) (Coef 4)
  have top : (span ℝ (Set.range a)).map f = ⊤ := by
    rw [Submodule.map_span,←Set.range_comp,show f ∘ a = F51.one from funext u,F51.all_one]
  obtain ⟨y,hy,eq⟩ := show x.1 ∈ (span ℝ (Set.range a)).map f by rw [top];trivial
  have q : y=x := sub_eq_zero.mp (leftZero self.ge (O.sub_mem (le hy) hx)
    (show y.1-x.1=0 from sub_eq_zero.mpr eq))
  exact q ▸ hy

end
end Spin51
#print axioms Spin51.pay

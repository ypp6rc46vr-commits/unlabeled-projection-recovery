import Check119.Iso51Chart
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Iso51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B D M : Sub} {E : FieldQ} {t k : ℕ}

theorem normalize (g : Gen E A) (large : 2≤count A)
    (nonzero : ∃ y : A, form y.val y.val ≠ 0)
    (x : A) (nz : x ≠ 0) (zero : form x.val x.val=0)
    (cap : trdeg ℚ E ≤ (t:Cardinal)) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤ ((t+(count A-2):ℕ):Cardinal) ∧
      ∃ y ∈ R F, ∃ r : ℝ,r≠0 ∧ y=r • x.val := by
  classical
  obtain ⟨b,mem⟩ := g.basis
  obtain ⟨i,hi⟩ : ∃ i,b.repr x i ≠ 0 := by
    by_contra! q
    apply nz;apply b.repr.injective;ext i;rw [q,map_zero];rfl
  have cost := P51.drop (free b i x) (chart b i mem nonzero x hi zero) (n:=count A-2)
    (by rw [Fintype.card_subtype_compl (fun j => j=i),Fintype.card_subtype_eq,Fintype.card_fin]
        unfold count at *
        omega)
  let G := IntermediateField.adjoin E (Set.range (free b i x))
  let F := G.restrictScalars ℚ
  have sub : E ≤ F := fun y hy => G.algebraMap_mem ⟨y,hy⟩
  have bd : trdeg ℚ F ≤ ((t+(count A-2):ℕ):Cardinal) := by
    letI : FaithfulSMul E G := (faithfulSMul_iff_algebraMap_injective E G).mpr (algebraMap E G).injective
    change trdeg ℚ G ≤ _
    rw [←trdeg_add_eq ℚ E,Nat.cast_add]
    exact add_le_add cap cost
  have val (f : Dom →ₗ[ℝ] ℝ) (m : ∀ j,f (b j).val ∈ E) : f x.val / b.repr x i ∈ F := by
    have eq := congrArg (f.comp A.subtype) (b.sum_repr x)
    rw [map_sum] at eq
    change ∑ j, (f.comp A.subtype) (b.repr x j • b j)=f x.val at eq
    rw [←eq,Finset.sum_div]
    apply F.sum_mem
    intro j _
    rw [map_smul,smul_eq_mul,←div_mul_eq_mul_div]
    apply F.mul_mem _ (sub (m j))
    by_cases e : j=i
    · rw [e,div_self hi];exact F.one_mem
    exact IntermediateField.subset_adjoin E _ ⟨⟨j,e⟩,rfl⟩
  refine ⟨F,sub,bd,(b.repr x i)⁻¹ • x.val,?_,_,inv_ne_zero hi,rfl⟩
  intro j
  change (b.repr x i)⁻¹ * x.val.1 j ∈ F ∧ (b.repr x i)⁻¹ * x.val.2 j ∈ F
  rw [←div_eq_inv_mul,←div_eq_inv_mul]
  exact ⟨val ((LinearMap.proj j).comp (LinearMap.fst ℝ _ _)) (fun k => (mem k j).1),
    val ((LinearMap.proj j).comp (LinearMap.snd ℝ _ _)) (fun k => (mem k j).2)⟩

end
end Iso51
#print axioms Iso51.normalize

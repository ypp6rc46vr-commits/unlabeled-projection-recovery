import Check119.Seven53Basis
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
namespace Seven53
open P50 Module Submodule Set Algebra
noncomputable section
variable {E F : FieldQ} {A B C : Sub} {t : ℕ}


theorem gen_basis {J : Type} (b : Basis J ℝ A) (mem : ∀ i,(b i).val ∈ R E) : Gen E A := by
  refine ⟨range (A.subtype ∘ b),?_,?_⟩
  · rintro _ ⟨i,rfl⟩;exact mem i
  rw [range_comp,←Submodule.map_span,b.span_eq,map_subtype_top]

theorem Gen.inside (a : Gen E A) (ba : B ≤ A) (cost : trdeg ℚ E ≤ t) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤
      ((t+finrank ℝ B*(finrank ℝ A-finrank ℝ B) : ℕ) : Cardinal) ∧ Gen F B := by
  obtain ⟨b,mem⟩ := a.basis
  let g (i) := (b.coord i).comp (Submodule.inclusion ba)
  have sep (x : B) (nz : x≠0) : ∃ i,g i x ≠0 := by
    by_contra! w
    apply nz
    apply (Submodule.inclusion_injective ba)
    apply b.repr.injective
    rw [map_zero,map_zero]
    ext i
    exact w i
  obtain ⟨F,le,cap,c,z⟩ := Q122.grass_forms g sep rfl E cost
  rw [Fintype.card_fin] at cap
  refine ⟨F,le,cap,gen_basis c (fun i => ?_)⟩
  have q := congrArg A.subtype (b.sum_repr (Submodule.inclusion ba (c i)))
  rw [map_sum] at q
  change _ = (c i).val at q
  rw [←q]
  apply (R F).sum_mem
  intro j _
  rw [map_smul]
  have hm : (b j).val ∈ R F := fun k => ⟨le (mem j k).1,le (mem j k).2⟩
  exact (R F).smul_mem (⟨g j (c i),z i j⟩ : F) hm

theorem Gen.grow (a : Gen E A) (c : Gen E C) (ab : A ≤ B) (bc : B ≤ C)
    (cost : trdeg ℚ E ≤ t) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤
      ((t+(finrank ℝ B-finrank ℝ A)*(finrank ℝ C-finrank ℝ B) : ℕ) : Cardinal) ∧ Gen F B := by
  obtain ⟨D,e,s,i⟩ := a.complement c (ab.trans bc)
  let U := D ⊓ B
  have eq : A ⊔ U = B := by
    unfold U;rw [←sup_inf_assoc_of_le D ab,s,inf_eq_right.mpr bc]
  have j : A ⊓ U = ⊥ := by unfold U;rw [←inf_assoc,i,bot_inf_eq]
  have u := A.finrank_sup_add_finrank_inf_eq U
  have d := A.finrank_sup_add_finrank_inf_eq D
  rw [eq,j,finrank_bot] at u
  rw [s,i,finrank_bot] at d
  obtain ⟨F,le,cap,p⟩ := e.inside (show U ≤ D from inf_le_left) cost
  have b : Gen F B := eq ▸ (a.mono le).sup p
  rw [show finrank ℝ D-finrank ℝ U=finrank ℝ C-finrank ℝ B by omega,
    show finrank ℝ U=finrank ℝ B-finrank ℝ A by omega] at cap
  exact ⟨F,le,cap,b⟩
end
end Seven53

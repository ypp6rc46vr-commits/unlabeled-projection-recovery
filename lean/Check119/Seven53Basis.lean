import Check119.Seven53Field
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
namespace Seven53
open P50 Module Submodule Set Algebra
noncomputable section
variable {E F : FieldQ} {A B C : Sub} {t : ℕ}

def cut (E : FieldQ) (A : Sub) : Submodule E Dom := R E ⊓ A.restrictScalars E

theorem Gen.cut_eq (a : Gen E A) : realify (cut E A)=A := by
  obtain ⟨S,h,rfl⟩ := a
  apply le_antisymm (span_le.mpr (fun _ hx => hx.2))
  exact span_mono (fun _ hx => ⟨h hx,subset_span hx⟩)

theorem Gen.complement (a : Gen E A) (b : Gen E B) (ab : A ≤ B) :
    ∃ D : Sub,Gen E D ∧ A ⊔ D = B ∧ A ⊓ D = ⊥ := by
  obtain ⟨T,h⟩ := (cut E A).exists_isCompl
  let D := T ⊓ cut E B
  have le : cut E A ≤ cut E B := fun _ hx => ⟨hx.1,ab hx.2⟩
  have sub : D ≤ R E := inf_le_right.trans inf_le_left
  refine ⟨realify D,⟨D,sub,rfl⟩,?_,?_⟩
  · rw [←a.cut_eq,←P50.join]
    unfold D
    rw [←sup_inf_assoc_of_le T le,h.sup_eq_top,top_inf_eq,b.cut_eq]
  rw [←a.cut_eq,←P50.meet (good E) (show cut E A ≤ R E from inf_le_left) sub]
  unfold D
  rw [←inf_assoc,h.inf_eq_bot,bot_inf_eq]
  exact bot_unique (span_le.mpr fun _ hx => hx)

theorem Gen.basis (a : Gen E A) :
    ∃ b : Basis (Fin (finrank ℝ A)) ℝ A, ∀ i,(b i).val ∈ R E := by
  obtain ⟨S,h,rfl⟩ := a
  obtain ⟨U,us,e,li⟩ := exists_linearIndependent ℝ S
  generalize w : span ℝ S = A at *
  let f := fun i : U => (⟨i.val,show i.val ∈ A from w ▸ subset_span (us i.property)⟩ : A)
  have lin : LinearIndependent ℝ f := LinearIndependent.of_comp A.subtype (by exact li)
  have top : ⊤ ≤ span ℝ (range f) := by
    have q := Submodule.map_span A.subtype (range f)
    rw [←range_comp,show A.subtype ∘ f = (fun i : U => i.val) from rfl,Subtype.range_coe,e] at q
    have l := congrArg (Submodule.comap A.subtype) q
    rw [comap_map_eq_of_injective A.subtype_injective] at l
    rw [l];exact fun x _ => x.property
  let b := Basis.mk lin top
  letI : Finite U := Module.Finite.finite_basis b
  letI : Fintype U := Fintype.ofFinite U
  let j : U ≃ Fin (finrank ℝ A) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨b.reindex j,fun i => ?_⟩
  rw [Basis.reindex_apply]
  unfold b;rw [Basis.mk_apply]
  exact show (j.symm i).val ∈ R E from h (us (j.symm i).property)
end
end Seven53

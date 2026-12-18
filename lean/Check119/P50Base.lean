import Check119.Q122ParamPair
namespace P50
open Module Set Submodule
variable {K : Type} [Field K] [Algebra K ℝ] {V : Type} [AddCommGroup V] [Module ℝ V]
  [Module K V] [IsScalarTower K ℝ V]

noncomputable def realify (A : Submodule K V) := span ℝ (A : Set V)

omit [Algebra K ℝ] [IsScalarTower K ℝ V] in
theorem up {A B : Submodule K V} (le : A ≤ B) : realify A ≤ realify B :=
  span_mono le

theorem join (A B : Submodule K V) : realify (A ⊔ B) = realify A ⊔ realify B := by
  unfold realify
  rw [←span_union,←span_span_of_tower K ℝ ((A : Set V) ∪ B),span_union,span_eq,span_eq]

theorem updim (A : Submodule K V) [FiniteDimensional K A] :
    finrank ℝ (realify A) ≤ finrank K A := by
  let b := finBasis K A
  let f := fun i => (b i).val
  have h : span K (range f) = A := by
    change span K (range (A.subtype ∘ b)) = A
    rw [range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,range_subtype]
  rw [←show span ℝ (range f) = realify A by
    unfold realify; rw [←span_span_of_tower K ℝ (range f),h]]
  simpa using (finrank_range_le_card (R:=ℝ) f)

variable [FiniteDimensional ℝ V] {R : Submodule K V} [FiniteDimensional K R]

theorem exact_dim (ok : finrank K R ≤ finrank ℝ (realify R))
    {A : Submodule K V} (le : A ≤ R) :
    finrank ℝ (realify A) = finrank K A := by
  obtain ⟨T,h⟩ := A.exists_isCompl
  let B := T ⊓ R
  have sup : A ⊔ B = R := by
    unfold B;rw [←sup_inf_assoc_of_le T le,h.sup_eq_top,top_inf_eq]
  have inf : A ⊓ B = ⊥ := by unfold B;rw [←inf_assoc,h.inf_eq_bot,bot_inf_eq]
  letI := finiteDimensional_of_le le
  letI := finiteDimensional_of_le (show B ≤ R from inf_le_right)
  have e := A.finrank_sup_add_finrank_inf_eq B
  rw [sup,inf,finrank_bot] at e
  have g := (realify A).finrank_sup_add_finrank_inf_eq (realify B)
  rw [←join,sup] at g
  have := updim B
  have := updim A
  omega

theorem meet (ok : finrank K R ≤ finrank ℝ (realify R))
    {A B : Submodule K V} (a : A ≤ R) (b : B ≤ R) :
    realify (A ⊓ B) = realify A ⊓ realify B := by
  apply eq_of_le_of_finrank_eq (le_inf (up inf_le_left) (up inf_le_right))
  have g := (realify A).finrank_sup_add_finrank_inf_eq (realify B)
  rw [←join,exact_dim ok (sup_le a b),exact_dim ok a,exact_dim ok b] at g
  rw [exact_dim ok (inf_le_left.trans a)]
  letI := finiteDimensional_of_le a
  letI := finiteDimensional_of_le b
  have := A.finrank_sup_add_finrank_inf_eq B
  omega
end P50

import Check119.P50Core
namespace P50
open Module Submodule Set
variable {d n : ℕ} {I : Type} [Fintype I]
abbrev Perm (n : ℕ) := Equiv.Perm (Fin (n+1))
abbrev Side (n d : ℕ) := Fin (n+1) → Vec d
def trim (f : Side n d) := fun i : Fin n => f i.castSucc
def diff (X Y : Side n d) (s : Perm n) := fun i => X i - Y (s i)
noncomputable def hull (X Y : Side n d) := span ℝ (range X ∪ range Y)
noncomputable def line (X Y : Side n d) (s : Perm n) := span ℝ (range (diff X Y s))
noncomputable def dim (X Y : Side n d) := finrank ℝ (hull X Y)
noncomputable def rank (X Y : Side n d) (s : Perm n) := finrank ℝ (line X Y s)

theorem trim_eq (X : Side n d) (c : ∑ i,X i = 0) :
    span ℚ (range (trim X)) = span ℚ (range X) := by
  refine le_antisymm (span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨i.castSucc,rfl⟩)) ?_
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Fin.lastCases ?_ (fun j => subset_span (mem_range_self (f:=trim X) j)) i
  rw [Fin.sum_univ_castSucc] at c
  rw [eq_neg_of_add_eq_zero_right c]
  exact neg_mem (sum_mem fun j _ => subset_span (mem_range_self (f:=trim X) j))

theorem lift_span {A B : Set (Vec d)} (e : span ℚ A = span ℚ B) : span ℝ A = span ℝ B := by
  rw [←span_span_of_tower ℚ ℝ A,e,span_span_of_tower]

theorem diff_sum (X Y : Side n d) (s : Perm n) (cx : ∑ i,X i = 0) (cy : ∑ i,Y i = 0) :
    ∑ i,diff X Y s i = 0 := by
  unfold diff
  rw [Finset.sum_sub_distrib,Equiv.sum_comp,cy,cx,sub_self]

theorem encode (X Y : Side n d) (s : Perm n) (cx : ∑ i,X i = 0) (cy : ∑ i,Y i = 0) :
    span ℚ (range (trim (diff X Y s)) ∪ range (trim X)) =
      span ℚ (range X ∪ range Y) := by
  rw [span_union,trim_eq _ (diff_sum X Y s cx cy),trim_eq X cx,←span_union]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact sub_mem (subset_span (Or.inl (mem_range_self i))) (subset_span (Or.inr (mem_range_self (s i))))
    exact subset_span (Or.inl (mem_range_self i))
  apply span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact subset_span (Or.inr (mem_range_self i))
  obtain ⟨j,rfl⟩ := s.surjective i
  have e : Y (s j) = X j - diff X Y s j := (sub_sub_cancel (X j) (Y (s j))).symm
  rw [e]
  exact sub_mem (subset_span (Or.inr (mem_range_self j))) (subset_span (Or.inl (mem_range_self j)))

theorem matching (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (X Y : Side n d) (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (s : Perm n) :
    Bound v (range X ∪ range Y) (price n n (dim X Y) (rank X Y s)) := by
  have p := core v hv (trim (diff X Y s)) (trim X)
  dsimp only at p
  rw [Fintype.card_fin,lift_span (encode X Y s cx cy),
    lift_span (trim_eq _ (diff_sum X Y s cx cy))] at p
  intro H U h u pos z
  have e := encode X Y s cx cy
  exact p H U (by rw [e];exact h) (fun i => by rw [e];exact u i) pos z

theorem seven (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (X Y : Side n d) (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (off : ∀ a b,X a ≠ Y b)
    (σ : I → Perm n) (z : ∀ i a,∑ j,diff X Y (σ i) a j*v (i,j)=0) (s : Perm n) :
    (∑ i,rank X Y (σ i)) < d * dim X Y + price n n (dim X Y) (rank X Y s) := by
  have sub (K : Type) [Field K] [Module K (Vec d)] (i) :
      range (diff X Y (σ i)) ⊆ span K (range X ∪ range Y) := by
    rintro _ ⟨a,rfl⟩
    exact sub_mem (subset_span (Or.inl (mem_range_self a))) (subset_span (Or.inr (mem_range_self _)))
  have pos : 0 < dim X Y := by
    apply finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨X 0 - Y 0, sub_mem (subset_span (Or.inl (mem_range_self 0)))
      (subset_span (Or.inr (mem_range_self 0)))⟩,fun e => off _ _ (sub_eq_zero.mp (congrArg Subtype.val e))⟩
  have p := matching v hv X Y cx cy s _ (fun i => range (diff X Y (σ i)))
    subset_span (sub ℚ) pos (by rintro i _ ⟨a,rfl⟩;exact z i a)
  refine lt_of_eq_of_lt ?_ p
  apply Finset.sum_congr rfl
  intro i _
  rw [inf_eq_right.mpr (span_le.mpr (sub ℝ i))]
  rfl
end P50

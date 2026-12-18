import Check119.Slope50Upper
noncomputable section
namespace Slope50
open Module Submodule P50 Finset Set
open scoped Classical
variable {n s : ℕ}

abbrev Code (n s : ℕ) := (Perm s → Fin (width n+1)) × Fin (width n+1)
def capped (H : sub (width n)) : Fin (width n+1) :=
  ⟨finrank ℝ H,Nat.lt_succ_of_le (H.finrank_le.trans_eq (by simp [Vec]))⟩
def table (P : Profile n s) (H : sub (width n)) : Code n s :=
  (fun g => capped (spaces P g ⊓ H),capped H)
def sat (w : Perm s → ℝ) (z : Code n s) := (∑ g,w g*(z.1 g).val) ≤ (z.2.val:ℝ)
def poly (A : Set (Code n s)) : Set (Perm s → ℝ) :=
  {w | (∀ g,0 ≤ w g) ∧ ∀ z ∈ A,sat w z}

theorem valid (P : Profile n s) (w : Perm s → ℝ) :
    Valid P w ↔ w ∈ poly (Set.range (table P)) := by
  simp only [Valid,poly,Set.mem_setOf_eq,Set.forall_mem_range,sat,table,capped]

theorem boxed (P : Profile n s) {w : Perm s → ℝ} (h : Valid P w) (g : Perm s) :
    w g ≤ 1 := by
  let H := spaces P g
  have k : 0 < finrank ℝ H := by
    apply finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨diff P.X P.Y g 0, subset_span (Set.mem_range_self _)⟩,
      fun e => P.off 0 (g 0) (sub_eq_zero.mp (congrArg Subtype.val e))⟩
  have le : w g * (finrank ℝ (spaces P g ⊓ H : sub (width n)):ℝ) ≤ finrank ℝ H :=
    (single_le_sum (f:=fun i => w i * (finrank ℝ (spaces P i ⊓ H : sub (width n)):ℝ))
      (fun i _ => mul_nonneg (h.1 i) (Nat.cast_nonneg _)) (mem_univ g)).trans (h.2 H)
  rw [show spaces P g ⊓ H = H from inf_idem H] at le
  exact le_of_mul_le_mul_right (le.trans_eq (one_mul _).symm) (by positivity)

theorem closed (A : Set (Code n s)) : IsClosed (poly A) := by
  have e : poly A = ((⋂ g, {w : Perm s → ℝ | 0 ≤ w g}) ∩
      (⋂ z ∈ A, {w : Perm s → ℝ | sat w z})) := by ext;simp [poly]
  rw [e]
  refine (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_biInter (fun z _ => ?_))
  unfold sat
  exact isClosed_le (by fun_prop) continuous_const

theorem compact (P : Profile n s) : IsCompact (poly (Set.range (table P))) := by
  refine (isCompact_Icc (a:=(0 : Perm s → ℝ)) (b:=1)).of_isClosed_subset (closed _) ?_
  intro w hw
  have h := (valid P w).mpr hw
  exact ⟨h.1,boxed P h⟩

theorem compact_scores (n : ℕ) : IsCompact (scores n) := by
  let A := fun s : Fin n => Set.range (fun P : Profile n s.val => Set.range (table P))
  let f := fun (s : Fin n) (a : Set (Code n s.val)) =>
    (fun w => ∑ g,w g) '' poly a
  have e : scores n = ⋃ s : Fin n,⋃ a ∈ A s,f s a := by
    ext y
    simp only [scores,Set.mem_setOf_eq,mem_iUnion,A,Set.mem_range,f,Set.mem_image]
    constructor
    · rintro ⟨s,P,w,h,rfl⟩
      exact ⟨⟨s,P.le⟩,_,⟨P,rfl⟩,w,(valid _ _).mp h,rfl⟩
    rintro ⟨s,a,⟨P,rfl⟩,w,h,rfl⟩
    exact ⟨s,P,w,(valid _ _).mpr h,rfl⟩
  rw [e]
  apply isCompact_iUnion
  intro s
  apply (Set.toFinite (A s)).isCompact_biUnion
  rintro a ⟨P,rfl⟩
  exact (compact P).image (by fun_prop)
end Slope50
#print axioms Slope50.valid
#print axioms Slope50.boxed
#print axioms Slope50.compact_scores

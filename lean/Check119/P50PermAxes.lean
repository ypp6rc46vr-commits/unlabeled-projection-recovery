import Check119.P50PermDim
import Check119.P50Setup
namespace P50Perm
open Finset P50 Module Submodule Equiv.Perm
noncomputable section
variable {d : ℕ} {X Y : Side 4 d} {g h t : P50.Perm 4}

theorem cross_dim (cx : ∑ i,X i=0) (s u : P50.Perm 4) :
    dim X Y + 1 ≤ P50.rank X Y s + P50.rank X Y u +
      finrank ℝ (L s ⊓ L u : Submodule ℝ (Pair 4)) := by
  let A := K X Y ⊓ L s
  let B := K X Y ⊓ L u
  have a : P50.rank X Y s + finrank ℝ A = 5 := intersect X Y s
  have b : P50.rank X Y u + finrank ℝ B = 5 := intersect X Y u
  have ab := finrank_sup_add_finrank_inf_eq A B
  have w := finrank_mono (show A ⊔ B ≤ K X Y from sup_le inf_le_left inf_le_left)
  have z := finrank_mono (show A ⊓ B ≤ L s ⊓ L u from
    inf_le_inf (show A ≤ L s from inf_le_right) (show B ≤ L u from inf_le_right))
  have k := dimK X Y cx
  omega

theorem common_le (off : ∀ i j,X i ≠ Y j) (one : P50.rank X Y g = 1)
    {i} (eq : g i=h i) : line X Y g ≤ line X Y h := by
  have ne : P50.diff X Y g i ≠ 0 := sub_ne_zero.mpr (off _ _)
  have l : span ℝ {P50.diff X Y g i} ≤ line X Y g :=
    (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self _))
  rw [←eq_of_le_of_finrank_eq l ((finrank_span_singleton ne).trans one.symm)]
  apply (span_singleton_le_iff_mem _ _).mpr
  apply subset_span
  exact ⟨i,by simp [P50.diff,eq]⟩

theorem axis_odd (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g≠line X Y h) (lo : 3 ≤ dim X Y) : sign (g⁻¹*h) = -1 := by
  have dis (i) : g i≠h i := fun eq =>
    ne (eq_of_le_of_finrank_eq (common_le off a eq) (a.trans b.symm))
  have e := cross_dim (Y:=Y) cx g h
  obtain ⟨w,f⟩ := disjoint_five g h dis
  exact f (by omega)

theorem axes_three (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (lo : 3 ≤ dim X Y)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1) (c : P50.rank X Y t=1) :
    line X Y g=line X Y h ∨ line X Y g=line X Y t ∨ line X Y h=line X Y t := by
  by_contra! z
  have e := axis_odd cx off a b z.1 lo
  have f := axis_odd cx off a c z.2.1 lo
  have k := axis_odd cx off b c z.2.2 lo
  have l : sign (g⁻¹*t) = 1 := by
    rw [show g⁻¹*t=(g⁻¹*h)*(h⁻¹*t) by simp [mul_assoc],map_mul,e,k]
    simp
  exact (by decide : (-1 : ℤˣ) ≠ 1) (f.symm.trans l)

theorem axes_four (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (lo : 4 ≤ dim X Y) (a : P50.rank X Y g=1) (b : P50.rank X Y h=1) :
    line X Y g=line X Y h := by
  by_contra ne
  have dis (i) : g i≠h i := fun eq =>
    ne (eq_of_le_of_finrank_eq (common_le off a eq) (a.trans b.symm))
  have e := cross_dim (Y:=Y) cx g h
  have z := (disjoint_five g h dis).1
  omega

theorem away_five (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (lo : 5 ≤ dim X Y) (a : P50.rank X Y g=1) (ne : ¬line X Y g ≤ line X Y t) :
    3 ≤ P50.rank X Y t := by
  have dis (i) : g i≠t i := fun eq => ne (common_le off a eq)
  have e := cross_dim (Y:=Y) cx g t
  have z := (disjoint_five g t dis).1
  omega

variable {I : Type} [Fintype I] {v : I × Fin d → ℝ} {σ : I → P50.Perm 4}

theorem line_zero (c : Case v X Y σ) (i : I) (x : Vec d) (hx : x ∈ line X Y (σ i)) :
    ∑ k,x k*v (i,k)=0 := by
  unfold line at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx;exact c.z i j
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply,add_mul,sum_add_distrib,a,b,zero_add]
  | smul a x _ b => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,b,mul_zero]

theorem axis_cap (c : Case v X Y σ) (g : P50.Perm 4) (A : Finset I)
    (inside : ∀ i ∈ A, line X Y g ≤ line X Y (σ i)) : A.card ≤ d-1 := by
  let x := P50.diff X Y g 0
  have ne : x ≠ 0 := sub_ne_zero.mpr (c.off _ _)
  have cap := Q122Count.capacity (by have := c.hd;omega)
    (Q122Count.spark_of_independent v c.alg) x 0 ne
  apply le_trans _ cap
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have eq := line_zero c i x (inside i hi (subset_span (Set.mem_range_self _)))
  simpa only [Tri119.proj,Pi.zero_apply,smul_zero,sum_const_zero,smul_eq_mul,
    zero_mul,mul_comm (v (i,_))] using eq

theorem rows_four (c : Case v X Y σ) (lo : 4 ≤ dim X Y) :
    (univ.filter fun i => P50.rank X Y (σ i)=1).card ≤ d-1 := by
  let A := univ.filter fun i => P50.rank X Y (σ i)=1
  rcases A.eq_empty_or_nonempty with z|⟨i,hi⟩
  · change A.card ≤ _
    simp [z]
  exact axis_cap c (σ i) A fun j hj =>
    (axes_four c.cx c.off lo (mem_filter.mp hi).2 (mem_filter.mp hj).2).le

theorem rows_three (c : Case v X Y σ) :
    (univ.filter fun i => P50.rank X Y (σ i)=1).card ≤ 2*(d-1) := by
  classical
  let A := univ.filter fun i => P50.rank X Y (σ i)=1
  change A.card ≤ _
  have rk (i) (hi : i ∈ A) : P50.rank X Y (σ i)=1 := (mem_filter.mp hi).2
  rcases A.eq_empty_or_nonempty with z|⟨i,hi⟩
  · simp [z]
  let P (j) := line X Y (σ i) = line X Y (σ j)
  have a := axis_cap c (σ i) (A.filter P) fun j hj => (mem_filter.mp hj).2.le
  have b : (A.filter fun j => ¬P j).card ≤ d-1 := by
    rcases (A.filter fun j => ¬P j).eq_empty_or_nonempty with z|⟨j,hj⟩
    · simp [z]
    obtain ⟨aj,nj⟩ := mem_filter.mp hj
    apply axis_cap c (σ j)
    intro k hk
    obtain ⟨ak,nk⟩ := mem_filter.mp hk
    exact (((axes_three c.cx c.off c.middle.1 (rk _ hi) (rk _ aj) (rk _ ak)).resolve_left nj).resolve_left nk).le
  rw [←filter_card_add_filter_neg_card_eq_card (s:=A) P]
  omega

theorem rows_five (c : Case v X Y σ) (lo : 5 ≤ dim X Y) (a : P50.rank X Y g=1) :
    (univ.filter fun i => P50.rank X Y (σ i) ≤ 2).card ≤ d-1 := by
  apply axis_cap c g
  intro i hi
  by_contra out
  exact (Nat.not_lt_of_ge (mem_filter.mp hi).2) (away_five c.cx c.off lo a out)

end
end P50Perm
#print axioms P50Perm.cross_dim
#print axioms P50Perm.common_le
#print axioms P50Perm.axis_odd
#print axioms P50Perm.axes_three
#print axioms P50Perm.axes_four
#print axioms P50Perm.away_five
#print axioms P50Perm.line_zero
#print axioms P50Perm.axis_cap
#print axioms P50Perm.rows_four
#print axioms P50Perm.rows_three
#print axioms P50Perm.rows_five

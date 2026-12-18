import Check119.Flag50Model
import Check119.Flag50Pack
namespace Flag50
open Submodule Module Set P50 Ent50
noncomputable section
abbrev J (s : ℕ) := Fin (s+1) ⊕ Fin (s+1)
theorem card (s : ℕ) : Fintype.card (J s) = 2*(s+1) := by simp [J,two_mul]
namespace Bad
variable {s d : ℕ} {I : Type} {v : I × Fin d → ℝ} (a : Bad v s)
def points : J s → Vec d := Sum.elim a.X a.Y
def flip (i : I) : Equiv.Perm (J s) :=
  (Equiv.sumCongr (a.σ i) (a.σ i).symm).trans (Equiv.sumComm _ _)
theorem inv (i : I) (j : J s) : a.flip i (a.flip i j) = j := by cases j <;> simp [flip]
theorem ne (i : I) (j : J s) : a.points j ≠ a.points (a.flip i j) := by
  cases j with
  | inl x => exact a.off _ _
  | inr y => exact (a.off _ _).symm
def T := range (Sum.elim (trim a.X) (trim a.Y))
theorem hull_eq : span ℚ a.T = span ℚ (range a.X ∪ range a.Y) := by
  have e : a.T = range (trim a.X) ∪ range (trim a.Y) := by
    ext x
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      exact Or.inr ⟨i,rfl⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    exact ⟨Sum.inr i,rfl⟩
  rw [e,span_union,trim_eq _ a.cx,trim_eq _ a.cy,←span_union]
theorem inside (j : J s) : a.points j ∈ span ℚ a.T := by
  rw [a.hull_eq]
  cases j with
  | inl x => exact subset_span (Or.inl (mem_range_self x))
  | inr y => exact subset_span (Or.inr (mem_range_self y))
def c := pack a.T a.points a.inside
def U (i : I) := line a.X a.Y (a.σ i)
theorem paired (i : I) (j : J s) : a.points j - a.points (a.flip i j) ∈ a.U i := by
  cases j with
  | inl x => exact subset_span (mem_range_self (f:=diff a.X a.Y (a.σ i)) x)
  | inr y =>
    obtain ⟨x,rfl⟩ := (a.σ i).surjective y
    simp only [points,flip,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
      Equiv.symm_apply_apply,Equiv.sumComm_apply,Sum.swap_inr,Sum.elim_inl,Sum.elim_inr]
    rw [←neg_sub]
    exact neg_mem (subset_span (mem_range_self (f:=diff a.X a.Y (a.σ i)) x))
theorem one (i) : 1 ≤ a.c.f (a.U i) := f_pair _ _ _ (a.paired i) (a.ne i)
theorem rank : finrank ℝ (span ℝ a.T) ≤ 2*s := by
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using finrank_range_le_card (R:=ℝ) (Sum.elim (trim a.X) (trim a.Y))

variable [Fintype I]
theorem feasible (alg : AlgebraicIndependent ℚ v) {n : ℕ} (le : s+1 ≤ n) :
    Budget a.c a.U (d+(((n-1)^2:ℕ):ℝ)) := by
  let r := finrank ℝ (span ℝ a.T)
  have er : r ≤ 2*s := a.rank
  have l : r*(Fintype.card (Fin s ⊕ Fin s)-r) ≤ (n-1)^2 := by
    rw [Fintype.card_sum,Fintype.card_fin,←two_mul]
    apply le_trans _ (Nat.pow_le_pow_left (show s ≤ n-1 by omega) 2)
    have e := Nat.sub_add_cancel er
    nlinarith [sq_nonneg ((r:ℤ)-s)]
  refine budget _ _ a.inside (general v alg (Sum.elim (trim a.X) (trim a.Y))) l
    (fun i => range (diff a.X a.Y (a.σ i))) ?_ ?_
  · rintro i _ ⟨j,rfl⟩
    exact sub_mem (a.inside (Sum.inl j)) (a.inside (Sum.inr (a.σ i j)))
  rintro i _ ⟨j,rfl⟩
  change (a.X j-a.Y (a.σ i j)) ⬝ᵥ (fun k => v (i,k))=0
  rw [dotProduct_comm,dotProduct_sub]
  exact sub_eq_zero.mpr (a.agree i j)
end Bad
end
end Flag50

import Check119.Slope50Compress
noncomputable section
namespace Slope50
open P50 Submodule Module
variable {n s r d : ℕ}

def Legal (X Y : Side s d) (w : Perm s → ℝ) := (∀ g,0 ≤ w g) ∧
  ∀ H : sub d,(∑ g,w g*finrank ℝ (line X Y g ⊓ H : sub d)) ≤ finrank ℝ H
def original (n : ℕ) : Set ℝ := {u | ∃ s r,s+1 ≤ n ∧ 1 ≤ r ∧ r ≤ 2*s ∧
    ∃ X Y : Side s r, X 0 = 0 ∧ (∑ i,X i) = ∑ i,Y i ∧
    (∀ i j,X i ≠ Y j) ∧ hull X Y = ⊤ ∧ ∃ w,Legal X Y w ∧ u = ∑ g,w g}

def shift (X : Side s d) (c : Vec d) := fun i => X i-c

theorem transfer {X Y : Side s d} {w : Perm s → ℝ}
    (h : Legal X Y w) (c : Vec d) : Legal (shift X c) (shift Y c) w := by
  have e (g : Perm s) : line (shift X c) (shift Y c) g = line X Y g := by
    unfold line
    have k : diff (shift X c) (shift Y c) g = diff X Y g := by ext;simp [diff,shift]
    rw [k]
  unfold Legal
  rw [show line (shift X c) (shift Y c) = line X Y from funext e];exact h

theorem transport {X Y : Side s d} {w : Perm s → ℝ}
    (h : Legal X Y w) (L : Vec d →ₗ[ℝ] Vec r) (M : Vec r →ₗ[ℝ] Vec d)
    (hx : ∀ i,M (L (X i)) = X i) (hy : ∀ i,M (L (Y i)) = Y i) :
    Legal (L ∘ X) (L ∘ Y) w := by
  refine ⟨h.1,fun H => le_trans ?_ ((h.2 (H.map M)).trans (Nat.cast_le.mpr (Submodule.finrank_map_le M H)))⟩
  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (contract X Y g L M hx hy H)) (h.1 g)

theorem fill {X Y : Side s d} (dim : finrank ℝ (hull X Y) = r)
    (L : Vec d →ₗ[ℝ] Vec r) (M : Vec r →ₗ[ℝ] Vec d)
    (inv : ∀ x ∈ hull X Y,M (L x) = x) : hull (L ∘ X) (L ∘ Y) = ⊤ := by
  let T := hull (L ∘ X) (L ∘ Y)
  have e : hull X Y ≤ T.map M := by
    apply span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨L (X i),subset_span (Or.inl (Set.mem_range_self (f:=L ∘ X) i)),
        inv _ (subset_span (Or.inl (Set.mem_range_self i)))⟩
    exact ⟨L (Y i),subset_span (Or.inr (Set.mem_range_self (f:=L ∘ Y) i)),
      inv _ (subset_span (Or.inr (Set.mem_range_self i)))⟩
  apply eq_of_le_of_finrank_eq le_top
  apply le_antisymm (Submodule.finrank_mono le_top)
  rw [finrank_top,show finrank ℝ (Vec r) = r by simp [Vec]] ;apply le_trans dim.ge
  exact (Submodule.finrank_mono e).trans (Submodule.finrank_map_le M T)

theorem hull_rank (P : Profile n s) :
    finrank ℝ (hull (shift P.X (P.X 0)) (shift P.Y (P.X 0))) ≤ 2*s := by
  have inc : hull (shift P.X (P.X 0)) (shift P.Y (P.X 0)) ≤ hull P.X P.Y := by
    apply span_le.mpr
    have m (i) : P.X i ∈ hull P.X P.Y := subset_span (Or.inl (Set.mem_range_self i))
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact sub_mem (m i) (m 0)
    exact sub_mem (subset_span (Or.inr (Set.mem_range_self i))) (m 0)
  apply le_trans (Submodule.finrank_mono inc)
  have e : Set.range (Sum.elim (trim P.X) (trim P.Y)) =
      Set.range (trim P.X) ∪ Set.range (trim P.Y) := by
    ext x
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      exact Or.inr ⟨i,rfl⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    exact ⟨Sum.inr i,rfl⟩
  have k := finrank_range_le_card (R:=ℝ) (Sum.elim (trim P.X) (trim P.Y))
  rw [Set.finrank,e,span_union,lift_span (trim_eq _ P.cx),lift_span (trim_eq _ P.cy),←span_union,
    Fintype.card_sum,Fintype.card_fin,←two_mul] at k
  exact k

end Slope50
#print axioms Slope50.transfer
#print axioms Slope50.transport
#print axioms Slope50.fill
#print axioms Slope50.hull_rank

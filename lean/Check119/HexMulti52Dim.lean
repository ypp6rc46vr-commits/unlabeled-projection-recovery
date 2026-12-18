import Check119.Hex52Split
import Check119.P50PermDim
set_option maxHeartbeats 1000000
namespace Hex52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 5} {g h l : P50.Perm 5}


theorem common (c : Case v X Y σ) (a : P50.rank X Y g=1) {i} (equal : g i=h i) :
    line X Y g ≤ line X Y h := by
  have nz : diff X Y g i ≠ 0 := sub_ne_zero.mpr (c.off _ _)
  have sub : span ℝ {diff X Y g i} ≤ line X Y g :=
    (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self _))
  rw [←eq_of_le_of_finrank_eq sub ((finrank_span_singleton nz).trans a.symm)]
  apply (span_singleton_le_iff_mem _ _).mpr
  exact subset_span ⟨i,by simp [diff,equal]⟩

theorem two_info (c : Case v X Y σ) (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) :
    dim X Y ≤ 4 ∧ count (L g ⊓ L h) ≤ 3 := by
  have sep (i) : g i≠h i := fun e =>
    ne (eq_of_le_of_finrank_eq (c.common a e) (a.trans b.symm))
  have small : count (L g ⊓ L h) ≤ 3 := by
    have r : 2*count (L g ⊓ L h) ≤ 6 := (disjoint_formula g h sep).1
    omega
  refine ⟨?_,small⟩
  obtain ⟨_,p,_,_,q,_⟩ := two_bound c g h
  have u := count_dual X Y g
  have w := count_dual X Y h
  omega

theorem two_dim (c : Case v X Y σ) (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) : dim X Y ≤ 4 :=
  (c.two_info a b ne).1

end
end Hex52.Case
#print axioms Hex52.Case.common
#print axioms Hex52.Case.two_info
#print axioms Hex52.Case.two_dim

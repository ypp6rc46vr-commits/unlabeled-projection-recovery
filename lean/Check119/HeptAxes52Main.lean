import Check119.HeptAxes52NoThird
set_option maxHeartbeats 1000000
namespace Hept52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem four (c : Case v X Y σ) (r : dim X Y=4)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) : False := by
  let A (p : P50.Perm 6) := univ.filter (fun i => line X Y p ≤ line X Y (σ i))
  let S := A g ∪ A h
  have cap (p) : (A p).card ≤ d-1 := c.axis_cap p _ (fun _ hi => (mem_filter.mp hi).2)
  have small : S.card ≤ (d-1)+(d-1) := (card_union_le _ _).trans (Nat.add_le_add (cap g) (cap h))
  have one (i) (t : P50.rank X Y (σ i)=1) : i ∈ S := by
    rcases c.noThird r a b ne t with e|e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,e.ge⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,e.ge⟩))
  have lower (i) : 2 ≤ P50.rank X Y (σ i) + (if i ∈ S then 1 else 0) := by
    have := c.pos (σ i)
    split
    · omega
    next u =>
      have m : P50.rank X Y (σ i)≠1 := fun e => u (one i e)
      omega
  have total := sum_le_sum (s:=univ) (fun i _ => lower i)
  rw [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,←sum_filter] at total
  simp only [sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] at total
  have := c.pairUpper r a b ne
  omega

end
end Hept52.Case
#print axioms Hept52.Case.four

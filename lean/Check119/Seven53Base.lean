import Check119.Seven53Two
import Check119.P50Match
import Check119.Q122CountSpark
namespace Seven53.Case
open P50 Finset Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}

theorem cap (c : Case v X Y σ) (g : Perm 6) :
    (∑ i,rank X Y (σ i)) < d * dim X Y + price 6 6 (dim X Y) (rank X Y g) :=
  seven v c.alg X Y c.cx c.cy c.off σ c.z g

theorem axis_cap (c : Case v X Y σ) (g : P50.Perm 6) (A : Finset I)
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

end Seven53.Case

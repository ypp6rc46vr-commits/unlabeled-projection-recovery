import Check119.Seven53Base
import Check119.Q122ParamNorm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Check119.P50PermDim
set_option maxHeartbeats 1000000
namespace Seven53.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}

theorem common (c : Case v X Y σ) (a : P50.rank X Y g=1) {i} (equal : g i=h i) :
    line X Y g ≤ line X Y h := by
  have nz : diff X Y g i ≠ 0 := sub_ne_zero.mpr (c.off _ _)
  have sub : span ℝ {diff X Y g i} ≤ line X Y g :=
    (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self _))
  rw [←eq_of_le_of_finrank_eq sub ((finrank_span_singleton nz).trans a.symm)]
  apply (span_singleton_le_iff_mem _ _).mpr
  exact subset_span ⟨i,by simp [diff,equal]⟩

abbrev Plane (X Y : Side 6 d) (g h : P50.Perm 6) := line X Y g ⊔ line X Y h

theorem step_in (X Y : Side 6 d) (g : P50.Perm 6) (i : Fin 7) :
    X i - Y (g i) ∈ line X Y g :=
  subset_span (Set.mem_range_self (f:=diff X Y g) i)

theorem across (X Y : Side 6 d) (g h : P50.Perm 6) {i j : Fin 7}
    (same : idx (g⁻¹*h) i = idx (g⁻¹*h) j) : X i-X j ∈ Plane X Y g h := by
  obtain ⟨k,hk⟩ := (idx_fiber _ same).exists_nat_pow_eq
  rw [←hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    let u := (g⁻¹*h)^k
    let m := step_in X Y g ((g⁻¹*h) (u i))
    have m' := step_in X Y h (u i)
    rw [Equiv.Perm.mul_apply,g.apply_inv_self] at m
    rw [pow_succ',Equiv.Perm.mul_apply]
    have q := (Plane X Y g h).sub_mem (mem_sup_right m') (mem_sup_left m)
    rw [sub_sub_sub_cancel_right] at q
    simpa only [u,sub_add_sub_cancel] using (Plane X Y g h).add_mem ih q

variable {U : Submodule ℝ (Vec d)}

theorem growAxis (a : P50.rank X Y g=1) (n : ¬ line X Y g ≤ U) :
    finrank ℝ (U ⊔ line X Y g : Submodule ℝ (Vec d)) = finrank ℝ U + 1 := by
  have t : U < U ⊔ line X Y g := lt_iff_le_not_ge.mpr
    ⟨le_sup_left,fun le => n (le_sup_right.trans le)⟩
  have := finrank_lt_finrank_of_lt t
  have := finrank_sup_add_finrank_inf_eq U (line X Y g)
  unfold P50.rank at a
  omega

theorem axisSum (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) : finrank ℝ (Plane X Y g h)=2 := by
  have n : ¬ line X Y h ≤ line X Y g := fun le =>
    ne (eq_of_le_of_finrank_eq le (b.trans a.symm)).symm
  exact (growAxis b n).trans (congrArg (·+1) a)


theorem separated (c : Case v X Y σ) (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (i) : g i≠h i := fun e =>
  ne (eq_of_le_of_finrank_eq (c.common a e) (a.trans b.symm))

theorem thirdDim (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (t : P50.rank X Y l=1)
    (out : ¬ line X Y l ≤ Plane X Y g h) :
    finrank ℝ (Plane X Y g h ⊔ line X Y l : Submodule ℝ (Vec d))=3 := by
  rw [growAxis t out,axisSum a b ne]

theorem flipOut (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (t : P50.rank X Y l=1)
    (out : ¬ line X Y l ≤ Plane X Y g h) : ¬ line X Y g ≤ Plane X Y h l := by
  intro bad
  have dl := thirdDim a b ne t out
  unfold Plane at *
  rw [sup_assoc,sup_eq_right.mpr bad] at dl
  have := finrank_sup_add_finrank_inf_eq (line X Y h) (line X Y l)
  unfold P50.rank at *
  omega

theorem smallPair (g h : P50.Perm 6) (dis : ∀ i,g i≠h i) : Fintype.card (Idx (g⁻¹*h)) ≤ 3 := by
  have a := (disjoint_formula g h dis).1
  rw [dim_joint] at a
  rw [idx_card]
  omega
theorem axisAway (c : Case v X Y σ) (a : P50.rank X Y g=1)
    (n : ¬ line X Y g ≤ line X Y h) :
    count (L g ⊓ L h) ≤ 3 ∧ dim X Y ≤ P50.rank X Y h + 3 := by
  have sep (i) : g i≠h i := fun e => n (c.common a e)
  have small : count (L g ⊓ L h) ≤ 3 := by
    have q : 2*count (L g ⊓ L h) ≤ 7 := (disjoint_formula g h sep).1
    omega
  refine ⟨small,?_⟩
  obtain ⟨_,p,_,_,q,_⟩ := two_bound c g h
  have u := count_dual X Y g
  have w := count_dual X Y h
  omega

theorem highUnique (c : Case v X Y σ) (lo : 5 ≤ dim X Y)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1) : line X Y g = line X Y h := by
  apply eq_of_le_of_finrank_eq _ (a.trans b.symm)
  by_contra n
  have := (c.axisAway a n).2
  omega

theorem axisLower (c : Case v X Y σ) (g : P50.Perm 6) (k : ℕ)
    (lo : ∀ i, (¬ line X Y g ≤ line X Y (σ i)) → k ≤ P50.rank X Y (σ i)) :
    (3*d)*k ≤ (∑ i,P50.rank X Y (σ i)) + (d-1)*(k-1) := by
  let A := univ.filter (fun i => line X Y g ≤ line X Y (σ i))
  have cap : A.card ≤ d-1 := c.axis_cap g A (fun _ hi => (mem_filter.mp hi).2)
  have bound (i) : k ≤ P50.rank X Y (σ i) + (if i ∈ A then k-1 else 0) := by
    split
    · have := c.pos (σ i)
      omega
    next u => exact le_trans (lo i (fun e => u (mem_filter.mpr ⟨mem_univ _,e⟩))) (by omega)
  have sum := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,←sum_filter] at sum
  simp only [sum_const,smul_eq_mul,filter_mem_eq_inter,univ_inter] at sum
  exact sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _)

theorem axisSix (c : Case v X Y σ) (r : dim X Y=6) (a : P50.rank X Y g=1) : False := by
  have lo := c.axisLower g 3 (fun _ n => by have := (c.axisAway a n).2;omega)
  have t := c.cap g
  rw [r,a] at t
  norm_num [price] at t
  have := c.hd
  omega

theorem axisSeven (c : Case v X Y σ) (r : dim X Y=7) (a : P50.rank X Y g=1) : False := by
  have lo := c.axisLower g 4 (fun _ n => by have := (c.axisAway a n).2;omega)
  have t := c.cap g
  rw [r,a] at t
  norm_num [price] at t
  have := c.hd
  omega

end
end Seven53.Case

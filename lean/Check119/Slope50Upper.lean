import Check119.Slope50Compress
noncomputable section
namespace Slope50
open Module P50 Flag50 Submodule Finset
open scoped Classical
variable {n s r d : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ}

theorem pack_all (b : Bad v s) (le : s+1 ≤ n) (alg : AlgebraicIndependent ℚ v) (H : sub d) :
    ∑ i,finrank ℝ (b.U i ⊓ H : sub d) ≤ (d+(n-1)^2)*finrank ℝ H := by
  by_cases hz : H = ⊥
  · subst H; simp [sub]
  have hp := finrank_lt_finrank_of_lt (lt_of_le_of_ne bot_le (Ne.symm hz))
  rw [finrank_bot] at hp
  let x := Sum.elim (trim b.X) (trim b.Y)
  let r := finrank ℝ (span ℝ (Set.range x))
  have q : r ≤ 2*s := b.rank
  have p : (2*s-r)*r ≤ (n-1)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left (show s ≤ n-1 by omega) 2)
    have e := Nat.sub_add_cancel q
    nlinarith [sq_nonneg ((r:ℤ)-s)]
  have z := all_subspaces x v alg (fun i => Set.range (diff b.X b.Y (b.σ i)))
    (by rintro i _ ⟨j,rfl⟩;exact sub_mem (b.inside (.inl j)) (b.inside (.inr (b.σ i j))))
    (by
      rintro i _ ⟨j,rfl⟩
      change (b.X j-b.Y (b.σ i j)) ⬝ᵥ (fun k => v (i,k)) = 0
      rw [dotProduct_comm,dotProduct_sub]
      exact sub_eq_zero.mpr (b.agree i j)) H
  simp only [Fintype.card_sum,Fintype.card_fin,←two_mul] at z
  refine z.trans ?_
  rw [add_mul,add_comm (d*_ : ℕ),mul_comm d]
  exact Nat.add_le_add_right (p.trans (Nat.le_mul_of_pos_right _ hp)) _

theorem score (b : Bad v s) (le : s+1 ≤ n) (hd : 0 < d) (alg : AlgebraicIndependent ℚ v) :
    (Fintype.card I:ℝ)/(d+C n) ∈ scores n := by
  obtain ⟨P,hP⟩ := compress b le
  let w (g : Perm s) := (∑ i, if b.σ i=g then (1:ℝ) else 0) / (d+C n)
  have pos : (0:ℝ) < d+C n := add_pos_of_pos_of_nonneg (by positivity) (cpos _)
  have eq (f : Perm s → ℝ) : (∑ g,w g * f g) = (∑ i,f (b.σ i))/(d+C n) := by
    simp only [w,div_mul_eq_mul_div,←sum_div,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp
  refine ⟨s,P,w,⟨fun g => div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) pos.le,?_⟩,?_⟩
  · intro W
    obtain ⟨H,h,k⟩ := hP W
    rw [eq,div_le_iff₀ pos,mul_comm]
    have z := (sum_le_sum (s:=univ) (fun i _ => k i)).trans
      ((pack_all b le alg H).trans (Nat.mul_le_mul_left _ h))
    unfold C
    exact_mod_cast z
  simpa using (eq (fun _ => 1)).symm

theorem bad_score (hd : 0 < d) (m : d ≤ Fintype.card I) (alg : AlgebraicIndependent ℚ v)
    (bad : ¬Recover n v) : (Fintype.card I:ℝ)/(d+C n) ∈ scores n := by
  obtain ⟨s,le,⟨b⟩⟩ := prepare alg m bad
  exact score b le hd alg

theorem typical_upper {u : ℝ} (hi : ∀ x ∈ scores n,x ≤ u) (hu : 1 ≤ u) (hd : 2 ≤ d) :
    Typical n d (⌊(d+C n)*u⌋₊+1) := by
  let m := ⌊(d+C n)*u⌋₊+1
  have pos : (0:ℝ) < d+C n := add_pos_of_pos_of_nonneg (by positivity) (cpos _)
  have h : ((d:ℝ)+C n)*u < m := by unfold m;push_cast;exact Nat.lt_floor_add_one _
  have l : d ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have q := mul_le_mul_of_nonneg_left hu pos.le
    rw [mul_one] at q
    exact_mod_cast (show (d:ℝ) ≤ m by linarith [cpos n])
  apply (Q122.ae_independent _).mono
  intro v alg
  by_contra bad
  have k := hi _ (bad_score (by omega) l alg bad)
  rw [Fintype.card_fin,div_le_iff₀ pos,mul_comm] at k
  exact h.not_ge k
end Slope50
#print axioms Slope50.pack_all
#print axioms Slope50.bad_score
#print axioms Slope50.typical_upper

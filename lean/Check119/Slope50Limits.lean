import Check119.Slope50Rational
noncomputable section
namespace Slope50
open Flag50 MeasureTheory
variable {n d : ℕ} {u : ℝ}

theorem arch {x y K : ℝ} (h : ∀ d : ℕ, 2 ≤ d → d*x ≤ d*y+K) : x ≤ y := by
  by_contra! ne
  obtain ⟨d,hd⟩ := exists_nat_gt (max (2:ℝ) (K/(x-y)))
  have a : (2:ℝ) < d := lt_of_le_of_lt (le_max_left ..) hd
  have b : K/(x-y) < d := lt_of_le_of_lt (le_max_right ..) hd
  rw [div_lt_iff₀ (sub_pos.mpr ne)] at b
  linarith [h d (by exact_mod_cast a.le)]

theorem qbig (hn : 2 ≤ n) : 2 ≤ Nat.log 2 (2*n) :=
  Nat.le_log_of_pow_le (by norm_num) (by norm_num;omega)

theorem available (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ((Nat.log 2 (2*n) * (d-1) : ℕ):ℝ)/(d+C n) ∈ scores n := by
  let m := Nat.log 2 (2*n) * (d-1)
  have hm : d ≤ m := by
    have h := Nat.mul_le_mul_right (d-1) (qbig hn)
    unfold m;omega
  obtain ⟨v,hv⟩ := (Q122.ae_independent (Fin m × Fin d)).exists
  have p := bad_score (by omega) (by simpa using hm : d ≤ Fintype.card (Fin m)) hv
    (Pow50.universal d n m hd (by omega) le_rfl v)
  rw [Fintype.card_fin] at p
  exact p

theorem optimum (hn : 2 ≤ n) : ∃ u : ℝ,IsGreatest (scores n) u := by
  obtain ⟨u,x,h⟩ := (compact_scores n).exists_isMaxOn
    ⟨_,available hn (by decide : 2 ≤ 2)⟩ continuous_id.continuousOn
  exact ⟨u,x,fun _ h' => h h'⟩

theorem lower_limit (hn : 2 ≤ n) (hu : IsGreatest (scores n) u) :
    (Nat.log 2 (2*n):ℝ) ≤ u := by
  apply arch (K:=C n*u + Nat.log 2 (2*n))
  intro d hd
  have z := hu.2 (available hn hd)
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (by positivity) (cpos n)),Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at z
  linarith

theorem upper_limit (hn : 2 ≤ n) (hu : u ∈ scores n) : u ≤ L n := by
  apply arch (K:=C n*L n + 1+2*width n*u+n.factorial)
  intro d hd
  have h : Typical n d (⌊cost d n⌋₊+1) := (first d n hn).1
  have t := typical_lower hu h
  have pos : 0 ≤ cost d n := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (cpos _))
    (le_trans (by norm_num) (length hn))
  have b := Nat.floor_le pos
  rw [Nat.cast_add,Nat.cast_one] at t
  unfold cost at *
  linarith

theorem alpha_bounds (hn : 2 ≤ n) (hu : IsGreatest (scores n) u) :
    2 ≤ u ∧ (Nat.log 2 (2*n):ℝ) ≤ u ∧ u ≤ L n := by
  have lo := lower_limit hn hu
  exact ⟨le_trans (by exact_mod_cast qbig hn) lo,lo,upper_limit hn hu.1⟩
end Slope50
#print axioms Slope50.available
#print axioms Slope50.optimum
#print axioms Slope50.alpha_bounds

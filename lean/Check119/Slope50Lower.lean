import Check119.Slope50Profile
noncomputable section
namespace Slope50
open Module P50 Flag50 MeasureTheory Finset
open scoped Classical
variable {n s m d k : ℕ}
def Typical (n d m : ℕ) := ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover n v

abbrev reps (w : Perm s → ℝ) (k : ℕ) := Σ g,Fin ⌊k*w g⌋₊

theorem count_reps (P : Profile n s) (w : Perm s → ℝ) (k : ℕ) :
    (k:ℝ)*(∑ g,w g) ≤ Fintype.card (reps w k)+(n.factorial:ℝ) := by
  have e : Fintype.card (Perm s) ≤ n.factorial := by
    simpa [P50.Perm,Fintype.card_perm] using Nat.factorial_le P.le
  have h := sum_le_sum (s:=univ) fun g _ => (Nat.lt_floor_add_one ((k:ℝ)*w g)).le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←mul_sum] at h
  apply h.trans
  unfold reps
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_fin,add_le_add_iff_left]
  exact_mod_cast e

theorem pack_reps {P : Profile n s} {w : Perm s → ℝ} (ok : Valid P w)
    (e : Fin m ↪ reps w k) (H : sub (width n)) :
    ∑ i,finrank ℝ (spaces P (e i).1 ⊓ H : sub (width n)) ≤ k*finrank ℝ H := by
  let R := fun g => finrank ℝ (spaces P g ⊓ H : sub (width n))
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun z : reps w k => R z.1)
    (subset_univ (univ.map e)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_map] at le
  refine le.trans ?_
  unfold reps
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (ok.2 H) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  rw [mul_sum] at h
  have t : (∑ g,(⌊k*w g⌋₊:ℝ)*R g) ≤ (k:ℝ)*finrank ℝ H := by
    apply le_trans _ h
    apply sum_le_sum
    intro g _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (ok.1 g)))
      (Nat.cast_nonneg _)
  exact_mod_cast t

theorem typical_lower {u : ℝ} (hu : u ∈ scores n) (good : Typical n d m) :
    ((d:ℝ)-2*width n)*u-n.factorial < m := by
  obtain ⟨s,P,w,ok,rfl⟩ := hu
  have fc : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  by_cases hd : 2*width n ≤ d
  · let k := d-2*width n
    have lo : Fintype.card (reps w k) < m := by
      by_contra! h
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin m) ≤ Fintype.card (reps w k) by simpa using h)
      obtain ⟨_,yes,no⟩ := (good.and (fail P (fun i => (e i).1) hd (pack_reps ok e))).exists
      exact no yes
    have e := count_reps P w k
    nth_rw 1 [show (k:ℝ) = d-2*width n by unfold k;rw [Nat.cast_sub hd];push_cast;rfl] at e
    linarith [show (Fintype.card (reps w k):ℝ) < m by exact_mod_cast lo]
  have h : (d:ℝ) ≤ 2*width n := by exact_mod_cast (le_of_not_ge hd)
  have p := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sum_nonneg (s:=univ) (fun g _ => ok.1 g))
  linarith [Nat.cast_nonneg (α:=ℝ) m]
end Slope50
#print axioms Slope50.count_reps
#print axioms Slope50.pack_reps
#print axioms Slope50.typical_lower

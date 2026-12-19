import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset

namespace OADistance119
theorem binomial_bound (m n : ℕ) (hn : 2 ≤ n) :
    (m.choose (m/32))^32 ≤ n^(7*m) := by
  let K := m/32
  have k : K ≤ m := by unfold K; omega
  have bound : 31^(m-K) * m.choose K ≤ 32^m := by
    have h := single_le_sum (s := range (m+1))
      (f := fun i => (1:ℕ)^i * 31^(m-i) * (m.choose i : ℕ))
      (fun _ _ => Nat.zero_le _) (show K ∈ range (m+1) by exact mem_range.mpr (by omega))
    have e := add_pow (1:ℕ) 31 m
    simp only [Nat.cast_id] at e
    simpa only [one_pow,one_mul] using h.trans e.ge
  have fact : (32:ℕ)^32 ≤ 31^31 * 2^7 := by decide
  have pos : 0 < 31^(31*m) := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ pos
  change 31^(31*m) * (m.choose K)^32 ≤ _
  calc
    _ ≤ 31^((m-K)*32) * (m.choose K)^32 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold K; omega))
    _ = (31^(m-K) * m.choose K)^32 := by rw [pow_mul,mul_pow]
    _ ≤ (32^m)^32 := Nat.pow_le_pow_left bound _
    _ = (32^32)^m := by rw [← pow_mul,← pow_mul,Nat.mul_comm m]
    _ ≤ (31^31 * 2^7)^m := Nat.pow_le_pow_left fact _
    _ = 31^(31*m) * 2^(7*m) := by rw [mul_pow,pow_mul,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

/-- Averages with a common positive denominator, compared after taking
the 32nd power, without real exponents or rounded probabilities. -/
theorem uniform_sum {A : Type} (s : Finset A) (f : A → ℕ) (w b : ℕ)
    (hf : ∀ i ∈ s, f i ^ 32 * w ≤ b) :
    (∑ i ∈ s, f i)^32 * w ≤ s.card^32 * b := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,top⟩ := s.exists_max_image f hne
  have le : ∑ i ∈ s, f i ≤ s.card * f a := s.sum_le_card_nsmul f (f a) top
  calc
    _ ≤ (s.card * f a)^32 * w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)
    _ = s.card^32 * (f a^32 * w) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (hf a ha)

/-- One pair: each K-set witness has probability ≤ n^(-21m/32).
The whole sum therefore has probability ≤ n^(-7m/16). -/
theorem pair_bound {A : Type} (s : Finset A) (f : A → ℕ) (m n N : ℕ)
    (hn : 2 ≤ n) (hs : s.card ≤ m.choose (m/32))
    (hf : ∀ i ∈ s, f i^32 * n^(21*m) ≤ N^32) :
    (∑ i ∈ s, f i)^32 * n^(14*m) ≤ N^32 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < n by omega) (n := 7*m))
  rw [mul_assoc,← pow_add,show 14*m+7*m=21*m by omega,Nat.mul_comm (N^32)]
  exact (uniform_sum s f _ _ hf).trans
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hs _).trans (binomial_bound m n hn)))

theorem total_bound {A : Type} (s : Finset A) (f : A → ℕ) (m n N r : ℕ)
    (hN : 0 < N) (hs : s.card ≤ r^2) (cut : r^32 < n^(7*m))
    (hf : ∀ i ∈ s, f i^32 * n^(14*m) ≤ N^32) :
    (∑ i ∈ s, f i) < N := by
  have strict : s.card^32 < n^(14*m) := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hs _)
    rw [← pow_mul,show (2:ℕ)*32=32*2 by decide,pow_mul,show 14*m=7*m*2 by omega,pow_mul]
    exact Nat.pow_lt_pow_left cut (by decide)
  have bound := (uniform_sum s f _ _ hf).trans_lt (Nat.mul_lt_mul_of_pos_right strict
    (Nat.pow_pos hN))
  by_contra! neg
  rw [Nat.mul_comm (n^(14*m))] at bound
  exact bound.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left neg _))

/-- n³ times the fourth power of the single-position collision probability is at most one. -/
theorem slot_bound (q n c N : ℕ) (hq : 16 < q) (hn : 2 ≤ n)
    (h : c * n * (q-2) ≤ N * (q-1)) : c^4*n^3 ≤ N^4 := by
  have hq' : (q-1)*15 ≤ (q-2)*16 := by omega
  have le : c*n*15 ≤ N*16 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q-2 by omega)
    rw [mul_right_comm,mul_right_comm N]
    exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc,mul_assoc]; exact Nat.mul_le_mul_left _ hq')
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16^4 by decide)
  calc
    _ ≤ c^4*n^3*(n*15^4) := Nat.mul_le_mul_left _ ((show (16:ℕ)^4 ≤ 2*15^4 by decide).trans
      (Nat.mul_le_mul_right _ hn))
    _ = (c*n*15)^4 := by ring
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left le _

theorem periods (m t : ℕ) (ht : 1 ≤ t) (hm : 256*t ≤ m) :
    m/32 + 8*t ≤ 16*t*(m/(128*t)) := by
  have l := Nat.div_add_mod m (128*t)
  have u := Nat.mod_lt m (show 0 < 128*t by omega)
  have a : 2 ≤ m/(128*t) := (Nat.le_div_iff_mul_le (show 0 < 128*t by omega)).mpr (by omega)
  have b := Nat.mul_le_mul_left t a
  rw [Nat.mul_assoc] at l ⊢
  omega

end OADistance119
#print axioms OADistance119.binomial_bound
#print axioms OADistance119.pair_bound
#print axioms OADistance119.total_bound
#print axioms OADistance119.slot_bound
#print axioms OADistance119.periods

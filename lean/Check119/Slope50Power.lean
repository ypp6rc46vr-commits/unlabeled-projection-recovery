import Check119.Slope50Limits
import Mathlib.Data.Nat.Factorization.Basic
noncomputable section
namespace Slope50
open Flag50
variable {n : ℕ} {u : ℝ}

theorem pow_eq (m k b : ℕ) (hb : b ≠ 0) (e : m^b = 2^k) : ∃ l : ℕ,m=2^l := by
  have h := congrArg (fun x : ℕ => x.factorization 2) e
  change (m^b).factorization 2 = (2^k : ℕ).factorization 2 at h
  rw [Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  refine ⟨m.factorization 2,(pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hb).mp ?_⟩
  rw [e,←pow_mul,mul_comm _ b,h]

theorem log_rat (hn : 2 ≤ n) (q : ℚ) (hq : (q:ℝ) = L n) : ∃ l : ℕ,n=2^l := by
  have pq : 0 ≤ q := by exact_mod_cast (show (0:ℝ) ≤ q by linarith [length hn])
  have e : ((2:ℝ)*n)^q.den = (2:ℝ)^q.num.toNat := by
    apply Real.logb_injOn_pos (by norm_num : (1:ℝ)<2) (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity))
    rw [Real.logb_pow,Real.logb_pow,Ent50.log_two,mul_one,show Real.logb 2 (2*n)=q from hq.symm,
      Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr pq)).symm
  obtain ⟨l,hl⟩ := pow_eq (2*n) q.num.toNat q.den q.den_ne_zero (by exact_mod_cast e)
  cases l with
  | zero => simp at hl
  | succ l =>
    rw [pow_succ'] at hl
    exact ⟨l,Nat.eq_of_mul_eq_mul_left (by norm_num) hl⟩

theorem equality (hn : 2 ≤ n) (hu : IsGreatest (scores n) u) :
    u = L n ↔ ∃ l : ℕ,n=2^l := by
  constructor
  · obtain ⟨q,e⟩ := rational hu
    exact fun h => log_rat hn q (e.trans h)
  rintro ⟨k,hk⟩
  refine le_antisymm (upper_limit hn hu.1) (le_trans ?_ (lower_limit hn hu))
  rw [L,N,hk,←pow_succ',Nat.log_pow Nat.one_lt_two]
  push_cast
  rw [←pow_succ',Real.logb_pow,Ent50.log_two,mul_one]
  simp
end Slope50
#print axioms Slope50.pow_eq
#print axioms Slope50.log_rat
#print axioms Slope50.equality

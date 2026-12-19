import Check119.Flag50Bad
import Check119.Ent50Budget
namespace Flag50
open Ent50 MeasureTheory
noncomputable section
variable {I : Type} [Fintype I] {d s n : ℕ} {v : I × Fin d → ℝ}
def N (n : ℕ) : ℝ := 2*n
def C (n : ℕ) : ℝ := ((n-1)^2 : ℕ)
def B (n : ℕ) := N n * (N n - 2)
def L (n : ℕ) := Real.logb 2 (N n)
def cost (d n : ℕ) := (d+C n)*L n
def cutoff (d n : ℕ) := (d+C n)*(L n - 1/(B n + 1))

theorem size (hn : 2 ≤ n) : 4 ≤ N n := by unfold N;exact_mod_cast (show 4 ≤ 2*n by omega)
theorem cpos (n : ℕ) : 0 ≤ C n := Nat.cast_nonneg _
theorem bpos (hn : 2 ≤ n) : 0 < B n := mul_pos (by linarith [size hn]) (by linarith [size hn])
theorem length (hn : 2 ≤ n) : 2 ≤ L n := by
  have m := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2*2)
    (show (2:ℝ)*2 ≤ N n by linarith [size hn])
  rw [Real.logb_mul (by norm_num) (by norm_num),log_two] at m
  unfold L;linarith

theorem large (hn : 2 ≤ n) (d : ℕ) : (d:ℝ) ≤ cutoff d n ∧ cutoff d n ≤ cost d n := by
  have h := bpos hn
  have r : 1/(B n+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have p := cpos n
  have q : 0 ≤ (d:ℝ)+C n := by positivity
  unfold cutoff cost
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show 1 ≤ L n - 1/(B n+1) by linarith [length hn]) q]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) q

theorem estimate (a : Bad v s) (alg : AlgebraicIndependent ℚ v) (le : s+1 ≤ n) :
    (Fintype.card I:ℝ) ≤ (d+C n)*f a.points ⊤ :=
  total _ _ a.inside _ _ (a.feasible alg le) a.one (add_nonneg (Nat.cast_nonneg _) (cpos n))

theorem core (hn : 2 ≤ n) (alg : AlgebraicIndependent ℚ v) (bad : ¬Recover n v) :
    (Fintype.card I:ℝ) ≤ cost d n := by
  by_cases m : d ≤ Fintype.card I
  · obtain ⟨s,le,⟨a⟩⟩ := prepare alg m bad
    refine (estimate a alg le).trans (mul_le_mul_of_nonneg_left ((f_le _ _).trans ?_)
      (add_nonneg (Nat.cast_nonneg _) (cpos n)))
    apply Real.logb_le_logb_of_le (by norm_num) (count_pos _)
    rw [card];unfold N;exact_mod_cast Nat.mul_le_mul_left 2 le
  exact le_trans (by exact_mod_cast (le_of_not_ge m) : (Fintype.card I:ℝ) ≤ d)
    ((large hn d).1.trans (large hn d).2)

theorem first (d n : ℕ) (hn : 2 ≤ n) :
    let m := ⌊cost d n⌋₊+1
    (∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover n v) ∧
      ∃ v : Fin m × Fin d → ℝ, Recover n v := by
  intro m
  have h : ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover n v := by
    apply (Q122.ae_independent _).mono
    intro v alg
    by_contra bad
    have e := core hn alg bad
    rw [Fintype.card_fin] at e
    unfold m at e
    rw [Nat.cast_add,Nat.cast_one] at e
    exact (Nat.lt_floor_add_one _).not_ge e
  exact ⟨h,h.exists⟩

theorem distinct (hn : 2 ≤ n) (a : Bad v s) (alg : AlgebraicIndependent ℚ v)
    (le : s+1 ≤ n) (many : cutoff d n < Fintype.card I) :
    s+1=n ∧ Function.Injective a.points := by
  have hi := many.trans_le (estimate a alg le)
  unfold cutoff at hi
  have pos := cpos n
  have lo := lt_of_mul_lt_mul_left hi (by positivity)
  have l : L n - 2/N n < f a.points ⊤ := by
    have k := penalty (size hn)
    have t : 1/(B n+1) < 2/N n := k.1.trans (k.2.1.trans_lt k.2.2)
    linarith
  have eq : s+1=n := by
    by_contra ne
    apply l.not_ge
    refine (f_le _ _).trans (log_loss (size hn) ?_ ?_)
    · rw [card];exact_mod_cast (show 2 ≤ 2*(s+1) by omega)
    rw [card,le_sub_iff_add_le,N];exact_mod_cast (show 2*(s+1)+2 ≤ 2*n by omega)
  refine ⟨eq,?_⟩
  intro i j e
  by_contra ne
  have t := collision a.points ne e
  rw [f_top] at l
  have nc : (Fintype.card (J s):ℝ)=N n := by rw [card,eq,N];push_cast;rfl
  rw [nc] at t l
  unfold L at l
  linarith
end
end Flag50

import Check119.OADistanceMain
import Mathlib.Algebra.Polynomial.BigOperators
open Finset Polynomial
namespace OADistance119
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Type}

omit [Fintype I] in
theorem polynomial_sum (p : I → ℚ) (J : Finset I) (k : ℕ) :
    (∏ i ∈ J, (X + C (p i))).coeff k =
      ∑ W ∈ J.powersetCard k, ∏ i ∈ J \ W, p i := by
  rw [prod_add (fun _ => X) (fun i => C (p i)),finset_sum_coeff,powersetCard_eq_filter,sum_filter]
  apply sum_congr rfl
  intro W _
  rw [prod_const,← map_prod,mul_comm,coeff_C_mul_X_pow]
  simp only [eq_comm (a:=k)]

variable (S : ∀ i, Finset (M i)) (P : ∀ i,M i → Prop) [∀ i,DecidablePred (P i)]

def chance (i : I) : ℚ := (((S i).filter (P i)).card : ℚ) / (S i).card

theorem conditional_hit_count (J : Finset I) :
    ∑ φ ∈ Fintype.piFinset S, hit P J φ =
      ∏ i, if i ∈ J then ((S i).filter (P i)).card else (S i).card := by
  let f := fun (i : I) (x : M i) => if i ∈ J then (if P i x then 1 else 0 : ℕ) else 1
  have ef (i : I) : ∑ x ∈ S i, f i x =
      if i ∈ J then ((S i).filter (P i)).card else (S i).card := by
    by_cases h : i ∈ J <;> simp [f,h]
  simp_rw [← ef]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro φ _
  simp [f,hit]

theorem conditional_hit (h : ∀ i, (S i).Nonempty) (J : Finset I) :
    ((∑ φ ∈ Fintype.piFinset S, hit P J φ : ℕ) : ℚ) / (Fintype.piFinset S).card =
      ∏ i ∈ J, chance S P i := by
  rw [conditional_hit_count,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,
    ← prod_div_distrib]
  have e (i : I) : ((if i ∈ J then ((S i).filter (P i)).card else (S i).card : ℕ) : ℚ)
      / (S i).card = if i ∈ J then chance S P i else 1 := by
    by_cases hi : i ∈ J
    · simp [hi,chance]
    simp [hi,div_self (Nat.cast_ne_zero.mpr (card_pos.mpr (h i)).ne' : ((S i).card : ℚ) ≠ 0)]
  simp only [e]
  simp

theorem conditional_coeff (h : ∀ i, (S i).Nonempty) (J : Finset I) :
    ((∑ φ ∈ Fintype.piFinset S, witnesses P J φ : ℕ) : ℚ) / (Fintype.piFinset S).card =
      (∏ i ∈ J, (X + C (chance S P i))).coeff (Fintype.card I/32) := by
  unfold witnesses
  rw [sum_comm,Nat.cast_sum,polynomial_sum,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl (fun W _ => by rw [← div_eq_mul_inv,conditional_hit S P h])

def shortStep {k : ℕ} (p : ℚ) (v : Vector ℚ (k+1)) : Vector ℚ (k+1) :=
  Vector.ofFn fun i => (if i.val = 0 then 0 else v[i.val - 1]) +
    p * v[i]

def small (k : ℕ) (p : ℚ[X]) := Vector.ofFn fun i : Fin (k+1) => p.coeff i.val

theorem shortStep_small (k : ℕ) (p : ℚ) (g : ℚ[X]) :
    shortStep p (small k g) = small k ((X + C p) * g) := by
  ext i hi
  simp [shortStep,small,add_mul,coeff_add,coeff_C_mul]
  cases i <;> simp [coeff_X_mul]

def calcCoeffs (k : ℕ) (p : I → ℚ) (L : List I) : Vector ℚ (k+1) :=
  L.foldr (fun i v => shortStep (p i) v) (Vector.ofFn fun i => if i.val = 0 then 1 else 0)

omit [Fintype I] in
theorem calcCoeffs_correct (k : ℕ) (p : I → ℚ) (L : List I) (h : L.Nodup) :
    calcCoeffs k p L = small k (∏ i ∈ L.toFinset, (X + C (p i))) := by
  induction L with
  | nil =>
    ext i hi
    simp [calcCoeffs,small,coeff_one]
  | cons i l ih =>
    obtain ⟨a,c⟩ := List.nodup_cons.mp h
    change shortStep (p i) (calcCoeffs k p l) = _
    rw [ih c,shortStep_small,List.toFinset_cons,prod_insert (by simpa using a)]

theorem computed_conditional (h : ∀ i, (S i).Nonempty) (J : Finset I) :
    ((∑ φ ∈ Fintype.piFinset S, witnesses P J φ : ℕ) : ℚ) / (Fintype.piFinset S).card =
      (calcCoeffs (Fintype.card I/32) (chance S P) J.toList)[Fintype.card I/32] := by
  rw [conditional_coeff S P h,calcCoeffs_correct _ _ _ (nodup_toList J)]
  simp [small]

end OADistance119
#print axioms OADistance119.conditional_coeff
#print axioms OADistance119.computed_conditional

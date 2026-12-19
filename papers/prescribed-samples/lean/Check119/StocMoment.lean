import Check119.StocTilt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Action.Pi

noncomputable section
namespace StocTilt119
open Real Finset
variable {D Q : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Q] [DecidableEq Q]

def hit (x y : D) (u v : Q) (f : Q → D) : ℝ := if x+f u = y+f v then 1 else 0

theorem hit_sum (x y : D) (u v : Q) (ne : u ≠ v) :
    (Fintype.card D:ℝ) * ∑ f : Q → D, hit x y u v f = Fintype.card (Q → D) := by
  let e := fun d : D => Equiv.addRight (fun i : Q => if i = u then d else 0)
  have row (f : Q → D) : ∑ d, hit x y u v (e d f) = 1 := by
    have eq (d : D) : x + e d f u = y + e d f v ↔ d = (y+f v) - (x+f u) := by
      simp only [e,Equiv.coe_addRight,Pi.add_apply,if_true,if_neg ne.symm,add_zero,
        ← add_assoc,eq_sub_iff_add_eq]
      rw [add_assoc d,add_comm d]
    simp [hit,eq]
  calc
    _ = ∑ _ : D, ∑ f : Q → D, hit x y u v f := by simp
    _ = ∑ d : D, ∑ f : Q → D, hit x y u v (e d f) :=
      sum_congr rfl (fun d _ => (Equiv.sum_comp (e d) (hit x y u v)).symm)
    _ = _ := by rw [sum_comm]; simp [row]

theorem column {n h b : ℝ} (hn : 1 < n) (hh : 1 ≤ h) (hb : |b| = tilt n h)
    (x y : D) (u v : Q) (nd : (Fintype.card D:ℝ) = n) :
    (∑ f : Q → D, exp (b*(hit x y u v f-1/n))) ≤
    (Fintype.card (Q → D):ℝ) * exp (tilt n h/(4*h) + (if u = v then tilt n h else 0)) := by
  have pos : 0 < n := by linarith
  by_cases e : u=v
  · rw [if_pos e,← nsmul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum
    intro f _
    have abs : |hit x y u v f - 1/n| ≤ 1 := by
      have a := (div_le_one pos).mpr hn.le
      have c : 0 < 1/n := by positivity
      unfold hit
      split <;> rw [abs_le] <;> constructor <;> linarith
    apply exp_le_exp.mpr
    have aa := tilt_pos hn hh
    have hd := div_nonneg aa.le (by linarith : 0 ≤ 4*h)
    apply (le_abs_self _).trans
    rw [abs_mul,hb]
    exact (mul_le_of_le_one_right aa.le abs).trans (le_add_of_nonneg_left hd)
  rw [if_neg e,add_zero]
  have s := hit_sum x y u v e
  rw [nd] at s
  have av : (∑ f : Q → D, hit x y u v f) = (Fintype.card (Q → D):ℝ)/n :=
    (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans s)
  have rep (f : Q → D) :
      exp (b*(hit x y u v f-1/n)) =
      (1+(exp b-1)*hit x y u v f)*exp (-(b/n)) := by
    rw [show b*(hit x y u v f-1/n) = b*hit x y u v f + -(b/n) by ring,exp_add]
    unfold hit
    split <;> simp
  simp_rw [rep]
  rw [← sum_mul,sum_add_distrib,← mul_sum,av,sum_const,card_univ,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (one_trial hn hh hb)
    (Nat.cast_nonneg (Fintype.card (Q → D))))
  ring

variable {m : ℕ}

def delta (x y : Fin m → D) : ℝ :=
  ∑ j, ((if x j = y j then (1:ℝ) else 0) - 1 / (Fintype.card D:ℝ))

def shifted (x : Fin m → D) (u : Fin m → Q) (f : Fin m → Q → D) :=
  fun j => x j + f j (u j)

theorem moment {n h b : ℝ} (hn : 1 < n) (hh : 1 ≤ h) (hb : |b| = tilt n h)
    (x y : Fin m → D) (u v : Fin m → Q) (nd : (Fintype.card D:ℝ) = n) :
    (∑ f, exp (b * delta (shifted x u f) (shifted y v f))) ≤
    (Fintype.card (Fin m → Q → D):ℝ) * exp ((m:ℝ)*(tilt n h/(4*h)) +
      ((univ.filter fun j => u j = v j).card:ℝ)*tilt n h) := by
  let g := fun j (f : Q → D) => exp (b*(hit (x j) (y j) (u j) (v j) f - 1/n))
  let k := fun j => tilt n h/(4*h) + (if u j = v j then tilt n h else 0)
  have per (f : Fin m → Q → D) :
      exp (b * delta (shifted x u f) (shifted y v f)) = ∏ j, g j (f j) := by
    unfold delta
    rw [nd,mul_sum,exp_sum]
    rfl
  simp_rw [per]
  rw [← Fintype.prod_sum g]
  refine (prod_le_prod (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le))
    (fun i _ => column hn hh hb (x i) (y i) (u i) (v i) nd)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,sum_add_distrib,
    ← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    Fintype.card_fun (α := Fin m), Fintype.card_fin,Nat.cast_pow]

end StocTilt119
end
#print axioms StocTilt119.hit_sum
#print axioms StocTilt119.column
#print axioms StocTilt119.moment

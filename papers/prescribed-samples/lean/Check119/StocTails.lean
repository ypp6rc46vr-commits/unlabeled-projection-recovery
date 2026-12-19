import Check119.StocMoment
import Check119.StocExpose

noncomputable section
namespace StocTilt119
open Real Finset
variable {D Q : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Q] [DecidableEq Q] {m : ℕ}

theorem two_sided {a L R : ℝ} (ha : 0 ≤ a) {F : Type} [Fintype F]
    (z : F → ℝ) (bad : F → Prop) [DecidablePred bad]
    (hb : ∀ i, bad i → L ≤ |z i|)
    (mom : ∀ b : ℝ, |b| = a → (∑ i, exp (b*z i)) ≤ (Fintype.card F : ℝ) * exp R) :
    ((univ.filter bad).card:ℝ) ≤ (Fintype.card F:ℝ)*(2*exp (R-a*L)) := by
  have one (i : F) : (if bad i then exp (a*L) else 0) ≤
      exp (a*z i) + exp (-a*z i) := by
    split
    next h =>
      have s := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb i h) ha)
      rcases le_total 0 (z i) with e|e
      · rw [abs_of_nonneg e] at s
        exact s.trans (le_add_of_nonneg_right (exp_pos _).le)
      · rw [abs_of_nonpos e,mul_neg,← neg_mul] at s
        exact s.trans (le_add_of_nonneg_left (exp_pos _).le)
    exact add_nonneg (exp_pos _).le (exp_pos _).le
  have u := sum_le_sum (s:=univ) fun i _ => one i
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib] at u
  have v := u.trans (add_le_add (mom a (abs_of_nonneg ha))
    (mom (-a) ((abs_neg _).trans (abs_of_nonneg ha))))
  rw [exp_sub,← mul_div_assoc,← mul_div_assoc]
  exact (le_div_iff₀ (exp_pos _)).mpr (by linarith)

theorem tail {h : ℕ} (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h)
    (x y : Fin m → D) (u v : Fin m → Q)
    (agree : 4*h*(univ.filter fun i => u i = v i).card ≤ m)
    (bad : (Fin m → Q → D) → Prop) [DecidablePred bad]
    (hb : ∀ f, bad f → (m:ℝ)/h ≤ |delta (shifted x u f) (shifted y v f)|) :
    ((univ.filter bad).card:ℝ) ≤
      (Fintype.card (Fin m → Q → D):ℝ) *
        (2*exp (-((m:ℝ)*log (Fintype.card D)/(16*(h:ℝ)^2)))) := by
  let n := (Fintype.card D:ℝ)
  let c := ((univ.filter fun i => u i = v i).card : ℝ)
  have hn' : 1 < n := by unfold n; exact_mod_cast (show 1 < Fintype.card D from hn)
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hc : 4*(h:ℝ)*c ≤ m := by unfold c; exact_mod_cast agree
  have mm := fun b e => moment hn' hh' (b:=b) e x y u v rfl
  refine (two_sided (tilt_pos hn' hh').le _ bad hb mm).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (spread hn' hh' (Nat.cast_nonneg _) hc)) (by norm_num)) (Nat.cast_nonneg _)

variable {I : Type} [Fintype I]

theorem failure_sum {h : ℕ} (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h)
    (pos : 0 < Fintype.card I)
    (cut : (2*(Fintype.card I)^2)^(16*h^2) < Fintype.card D ^ m)
    (X : I → Fin m → D) (tag : I → Fin m → Q)
    (agree : ∀ i j, i ≠ j → 4*h*(univ.filter fun k => tag i k = tag j k).card ≤ m)
    (bad : I × I → (Fin m → Q → D) → Prop) [∀ i,DecidablePred (bad i)]
    (hb : ∀ i j f, bad (i,j) f → i ≠ j ∧
      (m:ℝ)/h ≤ |delta (shifted (X i) (tag i) f) (shifted (X j) (tag j) f)|) :
    (∑ i, ((univ.filter (bad i)).card:ℝ)) < (Fintype.card (Fin m → Q → D):ℝ) := by
  let C := (Fintype.card (Fin m → Q → D):ℝ)
  let R := 2*exp (-((m:ℝ)*log (Fintype.card D)/(16*(h:ℝ)^2)))
  have u (ij : I × I) : ((univ.filter (bad ij)).card:ℝ) ≤ C*R := by
    obtain ⟨i,j⟩ := ij
    by_cases e : i = j
    · have z : (univ.filter (bad (i,j))) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun f hf => (hb i j f (mem_filter.mp hf).2).1 e
      rw [z,card_empty,Nat.cast_zero]
      unfold C R
      positivity
    exact tail hn hh _ _ _ _ (agree i j e) _ (fun f b => (hb i j f b).2)
  have c : 0 < C := by unfold C; exact_mod_cast (Fintype.card_pos (α := Fin m → Q → D))
  refine (sum_le_sum (s:=univ) (fun ij _ => u ij)).trans_lt ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul]
  have z : (Fintype.card I:ℝ)^2 * R < 1 := gate hn hh pos cut
  change _ < C
  convert mul_lt_mul_of_pos_left z c using 1 <;> ring

end StocTilt119
end
#print axioms StocTilt119.two_sided
#print axioms StocTilt119.tail
#print axioms StocTilt119.failure_sum

import Check119.StocFar

noncomputable section
namespace StocTilt119
open Real Finset

theorem half_log_large {n h : ℝ} (hh : 4 ≤ h) (big : 16*h^2 ≤ n) :
    1 < log n / 2 ∧ h < n := by
  have l := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 4) hh
  have le : (2:ℝ)^8 ≤ n := by nlinarith
  have z := Real.log_le_log (by norm_num) le
  rw [log_pow] at z
  have y := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at y z
  constructor
  · linarith
  · nlinarith

theorem large_trial {n h b : ℝ} (hh : 4 ≤ h) (big : 16*h^2 ≤ n) (hb : b = log n / 2) :
    (1+(exp b-1)/n) * exp (-(b/n)) ≤ exp (1/(4*h)) := by
  have n0 : 0 < n := by linarith [(half_log_large hh big).2]
  have b0 : 0 < b := by linarith [(half_log_large hh big).1]
  have sq : exp b * exp b = n := by rw [← exp_add,hb,add_halves,exp_log n0]
  have hv : 4*h ≤ exp b := by nlinarith [exp_pos b]
  have r : (exp b-1-b)/n ≤ 1/(4*h) := by
    apply (div_le_div_iff₀ n0 (by positivity)).mpr
    have s := mul_le_mul_of_nonneg_left hv (exp_pos b).le
    linarith [mul_pos b0 (show 0 < h by linarith)]
  have t := add_one_le_exp ((exp b-1)/n)
  rw [add_comm] at t
  refine (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,← sub_eq_add_neg,← sub_div]
  exact r

theorem large_spread {m c n h : ℝ} (hh : 4 ≤ h) (big : 16*h^2 ≤ n)
    (hm : 0 < m) (hc : 4*h*c ≤ m) :
    m * (1/(4*h)) + c*(log n/2) - log n/2*(m/h) < -(m*log n/(4*h)) := by
  have p : 0 < h := by linarith
  have b := (half_log_large hh big).1
  have le : c ≤ m/(4*h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right le
    (by linarith : 0 ≤ log n/2))) le_rfl).trans_lt ?_
  field_simp
  linarith [mul_lt_mul_of_pos_left b hm]

theorem large_gate {N m h n : ℕ} (hh : 4 ≤ h)
    (hp : 0 < N) (cut : N^(8*h) ≤ n^m) :
    (N:ℝ)^2 * exp (-((m:ℝ)*log n/(4*(h:ℝ)))) ≤ 1 := by
  have realCut : (N:ℝ)^(8*h) ≤ (n:ℝ)^m := by exact_mod_cast cut
  have l := log_le_log (by positivity) realCut
  rw [log_pow,log_pow] at l
  push_cast at l
  have cmp : log ((N:ℝ)^2) ≤ (m:ℝ)*log n/(4*(h:ℝ)) := by
    rw [log_pow]; push_cast
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have z := exp_le_exp.mpr cmp
  rw [exp_log (by positivity)] at z
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr z

variable {D Q : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
theorem large_column {n h b : ℝ} (hh : 4 ≤ h) (big : 16*h^2 ≤ n) (hb : b = log n/2)
    (x y : D) (u v : Q) (nd : (Fintype.card D:ℝ) = n) :
    (∑ f : Q → D, exp (b*(hit x y u v f-1/n))) ≤
    (Fintype.card (Q → D):ℝ) * exp (1/(4*h) + (if u = v then b else 0)) := by
  have pos : 0 < n := by linarith [(half_log_large hh big).2]
  by_cases e : u=v
  · rw [if_pos e,← nsmul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum
    intro f _
    have a : 0 < b := by linarith [(half_log_large hh big).1]
    have hd : 0 ≤ 1/(4*h) := by positivity
    have c : 0 < 1/n := by positivity
    apply exp_le_exp.mpr
    exact (mul_le_of_le_one_right a.le (by unfold hit; split <;> linarith)).trans
      (le_add_of_nonneg_left hd)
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
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (large_trial hh big hb)
    (Nat.cast_nonneg (Fintype.card (Q → D))))
  ring

variable {m : ℕ}

theorem large_moment {n h b : ℝ} (hh : 4 ≤ h) (big : 16*h^2 ≤ n) (hb : b = log n/2)
    (x y : Fin m → D) (u v : Fin m → Q) (nd : (Fintype.card D:ℝ) = n) :
    (∑ f, exp (b * delta (shifted x u f) (shifted y v f))) ≤
    (Fintype.card (Fin m → Q → D):ℝ) * exp ((m:ℝ)*(1/(4*h)) +
      ((univ.filter fun j => u j = v j).card:ℝ)*b) := by
  let g := fun j (f : Q → D) => exp (b*(hit (x j) (y j) (u j) (v j) f - 1/n))
  let k := fun j => 1/(4*h) + (if u j = v j then b else 0)
  have per (f : Fin m → Q → D) :
      exp (b * delta (shifted x u f) (shifted y v f)) = ∏ j, g j (f j) := by
    unfold delta
    rw [nd,mul_sum,exp_sum]
    rfl
  simp_rw [per]
  rw [← Fintype.prod_sum g]
  refine (prod_le_prod (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le))
    (fun i _ => large_column hh big hb (x i) (y i) (u i) (v i) nd)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,sum_add_distrib,
    ← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    Fintype.card_fun (α := Fin m), Fintype.card_fin,Nat.cast_pow]

theorem one_sided {a L R : ℝ} (ha : 0 ≤ a) {F : Type} [Fintype F]
    (z : F → ℝ) (bad : F → Prop) [DecidablePred bad]
    (hb : ∀ i, bad i → L ≤ z i)
    (mom : (∑ i, exp (a*z i)) ≤ (Fintype.card F : ℝ) * exp R) :
    ((univ.filter bad).card:ℝ) ≤ (Fintype.card F:ℝ)*exp (R-a*L) := by
  have one (i : F) : (if bad i then exp (a*L) else 0) ≤ exp (a*z i) := by
    split
    next h => exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb i h) ha)
    exact (exp_pos _).le
  have u := sum_le_sum (s:=univ) fun i _ => one i
  rw [← sum_filter,sum_const,nsmul_eq_mul] at u
  rw [exp_sub,← mul_div_assoc]
  exact (le_div_iff₀ (exp_pos _)).mpr (u.trans mom)

omit [AddCommGroup D] in
theorem no_low {h : ℕ} (hh : 4 ≤ h) (hm : 0 < m) (big : 16*h^2 ≤ Fintype.card D)
    (x y : Fin m → D) (ht : (m:ℝ)/h ≤ |delta x y|) :
    (m:ℝ)/h ≤ delta x y := by
  have hn : h < Fintype.card D := by nlinarith
  have hl : (m:ℝ)/Fintype.card D < (m:ℝ)/h :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by exact_mod_cast hn)
  rcases le_abs.mp ht with l|r
  · exact l
  rw [delta,sum_sub_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one_div] at r
  have hp := Nat.cast_nonneg (α:=ℝ) ((univ.filter fun i => x i = y i).card)
  linarith

theorem large_tail {h : ℕ} (hh : 4 ≤ h) (hm : 0 < m) (big : 16*h^2 ≤ Fintype.card D)
    (x y : Fin m → D) (u v : Fin m → Q)
    (agree : 4*h*(univ.filter fun i => u i = v i).card ≤ m)
    (bad : (Fin m → Q → D) → Prop) [DecidablePred bad]
    (hb : ∀ f, bad f → (m:ℝ)/h ≤ |delta (shifted x u f) (shifted y v f)|) :
    ((univ.filter bad).card:ℝ) <
      (Fintype.card (Fin m → Q → D):ℝ) *
        exp (-((m:ℝ)*log (Fintype.card D)/(4*(h:ℝ)))) := by
  let n := (Fintype.card D:ℝ)
  let c := ((univ.filter fun i => u i = v i).card : ℝ)
  have hh' : 4 ≤ (h:ℝ) := by exact_mod_cast hh
  have hbig : 16*(h:ℝ)^2 ≤ n := by unfold n; exact_mod_cast big
  have hc : 4*(h:ℝ)*c ≤ m := by unfold c; exact_mod_cast agree
  have mm := large_moment hh' hbig rfl x y u v rfl
  have up := fun f b => no_low hh hm big _ _ (hb f b)
  have hp : 0 ≤ log n / 2 := by linarith [(half_log_large hh' hbig).1]
  refine (one_sided hp _ bad up mm).trans_lt ?_
  have cf : 0 < (Fintype.card (Fin m → Q → D):ℝ) := by
    exact_mod_cast (Fintype.card_pos (α:=Fin m → Q → D))
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr
    (large_spread hh' hbig (by positivity : 0 < (m:ℝ)) hc)) cf

variable {I : Type} [Fintype I] [DecidableEq I] {h : ℕ}

theorem initial_large (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h) (hm : 0 < m)
    (pos : 0 < Fintype.card I) (big : 16*h^2 ≤ Fintype.card D)
    (cut : (Fintype.card I)^(8*h) ≤ Fintype.card D ^ m)
    (X : I → Fin m → D) (tag : I → Fin m → Q)
    (agree : ∀ i j, i ≠ j → 4*h*(univ.filter fun k => tag i k = tag j k).card ≤ m) :
    (∑ i, ((univ.filter (fail h X tag i)).card:ℝ)) < (Fintype.card (Fin m → Q → D):ℝ) := by
  let C := (Fintype.card (Fin m → Q → D):ℝ)
  let R := exp (-((m:ℝ)*log (Fintype.card D)/(4*(h:ℝ))))
  have c : 0 < C := by unfold C; exact_mod_cast (Fintype.card_pos (α := Fin m → Q → D))
  have u (ij : I × I) : ((univ.filter (fail h X tag ij)).card:ℝ) < C*R := by
    obtain ⟨i,j⟩ := ij
    by_cases e : i = j
    · have z : (univ.filter (fail h X tag (i,j))) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun f hf =>
          ((fail_iff hn hh X tag i j f).mp (mem_filter.mp hf).2).1 e
      rw [z,card_empty,Nat.cast_zero]
      exact mul_pos c (exp_pos _)
    exact large_tail hh hm big _ _ _ _ (agree i j e) _
      (fun f b => ((fail_iff hn hh X tag i j f).mp b).2)
  haveI : Nonempty I := Fintype.card_pos_iff.mp pos
  refine (sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun ij _ => u ij)).trans_le ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul]
  have z : (Fintype.card I:ℝ)^2 * R ≤ 1 := large_gate hh pos cut
  change _ ≤ C
  convert mul_le_mul_of_nonneg_left z c.le using 1 <;> ring

end StocTilt119
end
#print axioms StocTilt119.half_log_large
#print axioms StocTilt119.large_trial
#print axioms StocTilt119.large_spread
#print axioms StocTilt119.large_gate
#print axioms StocTilt119.large_column
#print axioms StocTilt119.large_moment
#print axioms StocTilt119.one_sided
#print axioms StocTilt119.no_low
#print axioms StocTilt119.large_tail
#print axioms StocTilt119.initial_large

import Check119.StocGrowth

set_option exponentiation.threshold 4096
namespace StocGrowth119
open StocSize119 Nat

theorem scale (n t A X D : ℕ) (hn : 2 ≤ n)
    (hx : X ≤ 2^(A*t)) (hd : A ≤ D*log 2 n) : X ≤ (n^t)^D := by
  refine hx.trans ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t hd)).trans ?_)
  rw [mul_comm D,mul_assoc (log 2 n),mul_comm D t,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) t) D

theorem ratio_height (m t K : ℕ) (_ht : 1 ≤ t) (hk : 1 ≤ K) (h : m ≤ K*t) :
    height m t ≤ max 4 (log 2 K+1) := by
  have a : 2*m/t ≤ K*2 := by
    apply Nat.div_le_of_le_mul
    exact (Nat.mul_le_mul_left _ h).trans (le_of_eq (by ring))
  have u := Nat.log_mono_right (b:=2) a
  rw [Nat.log_mul_base (by decide) (by omega : K ≠ 0)] at u
  exact max_le_max_left _ u

theorem input_scale (m n t w : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (wl : n^t ≤ w) :
    initial m n t ≤ pick m n t w ^ 96 := by
  unfold pick
  split
  · rename_i h
    have high := ratio_height _ _ _ ht (by omega : 1 ≤ n) h.1
    have a := Nat.log_pos (by decide : 1 < 2) hn
    have c : clog 2 n ≤ log 2 n + 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_pow_succ_log_self (by decide) n).le
    have d : J m n t ≤ 6*log 2 n := by unfold J; omega
    have u := (logs m n t hn).2.2
    exact (scale n t _ _ 96 hn (initial_bits m n t ht hn) (by omega)).trans
      (Nat.pow_le_pow_left wl _)
  exact Nat.le_self_pow (by decide) _

theorem pick_le (m n t w : ℕ) :
    pick m n t w ≤ candidate m n t w :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide)))

theorem low_scale (m n t w : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (hw : w ≤ fallback m n t) (hr : m ≤ 2^32*t) :
    initial m n t ≤ (n^t)^1600 ∧ candidate m n t w ≤ (n^t)^30000000 := by
  have hh := ratio_height m t (2^32) ht (by decide) hr
  rw [Nat.log_pow (by decide)] at hh
  have y := (log_base m n t hn).trans (Nat.mul_le_mul_right _
    (show 3*height m t ≤ 99 by omega))
  have d := (logs m n t hn).2.2
  have k : E m n t w ≤ 300000*J m n t := by
    obtain ⟨a,l,_⟩ := logs m n t hn
    apply Nat.le_of_mul_le_mul_right _ (ht.trans hm)
    refine (excess m n t w ht hm hn hw).trans ?_
    have u := Nat.mul_le_mul_right (8192*J m n t) (Nat.mul_le_mul (by omega : height m t ≤ 33) hm)
    have z := Nat.mul_le_mul_right m (show 2*J m n t+50+134*j m n t ≤ 186*J m n t by omega)
    nlinarith
  exact ⟨scale n t _ _ _ hn (initial_bits m n t ht hn) (by omega),
    scale n t _ _ _ hn (candidate_bits m n t w ht hn hw) (by omega)⟩

theorem all_scales (m n t w : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (wl : n^t ≤ w) (hw : w ≤ fallback m n t) :
    let N := output m n t w
    initial m n t ≤ N^1600 ∧ candidate m n t w ≤ N^30000000 := by
  intro N
  have lb : n^t ≤ N := output_lower m n t w hn wl
  rcases le_total m (2^32*t) with low|high'
  · obtain ⟨a,c⟩ := low_scale _ _ _ _ ht hm hn hw low
    have z (x y v k : ℕ) (hx : x ≤ y^k) (hy : y ≤ v) : x ≤ v^k :=
      hx.trans (Nat.pow_le_pow_left hy k)
    exact ⟨z _ _ _ 1600 a lb,z _ _ _ 30000000 c lb⟩
  have eq : N = candidate m n t w := (gates m n t w ht hn wl hw high').2.2
  have np : 0 < N := (Nat.pow_pos (by omega : 0 < n)).trans_le lb
  have p : pick m n t w ≤ N := (pick_le m n t w).trans_eq eq.symm
  have self (k : ℕ) (hk : k ≠ 0) : candidate m n t w ≤ N^k := eq.ge.trans (Nat.le_self_pow hk N)
  exact ⟨(input_scale _ _ _ _ ht hn wl).trans ((Nat.pow_le_pow_left p _).trans
    (Nat.pow_le_pow_right np (by decide))),self 30000000 (by decide)⟩

def used_fallback (m n t w : ℕ) : Prop :=
  (m ≤ n*t ∧ fallback m n t ≤ initial m n t) ∨
  ¬(512*height m t*t ≤ m ∧ (2*candidate m n t w^2)^(16*height m t^2) < n^m)

theorem fallback_scale :
    ∃ D : ℕ, ∀ m n t w : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n → n^t ≤ w → w ≤ fallback m n t →
    used_fallback m n t w → fallback m n t ≤ output m n t w ^ D := by
  obtain ⟨D,hD⟩ := bounded_work (2^32)
  refine ⟨max D 1600,?_⟩
  intro m n t w ht hm hn wl hw used
  have p := (Nat.pow_pos (by omega : 0 < n)).trans_le (output_lower m n t w hn wl)
  rcases used with h|h
  · have z := h.2.trans (all_scales m n t w ht hm hn wl hw).1
    exact z.trans (Nat.pow_le_pow_right p (le_max_right _ _))
  have low : m ≤ 2^32*t := le_of_not_ge (fun big =>
    let g := gates m n t w ht hn wl hw big
    h ⟨g.1,g.2.1⟩)
  exact (hD m n t w ht hm hn low wl).2.trans (Nat.pow_le_pow_right p (le_max_left _ _))

theorem lp_scale (m n t w : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (wl : n^t ≤ w) (hw : w ≤ fallback m n t) :
    2^min m (2*L m n t*t) ≤ output m n t w^3200 := by
  let u := min m (2*L m n t*t)
  have p : 0 < initial m n t := (Nat.pow_pos (by omega : 0 < n)).trans_le (initial_lower m n t hn)
  have y : 2^(L m n t*t) ≤ initial m n t := by
    have c : 0 < copies n t (monomials u t) := Nat.pos_of_mul_pos_left p
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ c)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a := (all_scales m n t w ht hm hn wl hw).1
  have x := Nat.pow_le_pow_left (y.trans a) 2
  rw [← pow_mul,← pow_mul] at x
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) x
  rw [mul_comm _ 2,← mul_assoc]
  exact min_le_right _ _

end StocGrowth119
#print axioms StocGrowth119.scale
#print axioms StocGrowth119.ratio_height
#print axioms StocGrowth119.input_scale
#print axioms StocGrowth119.pick_le
#print axioms StocGrowth119.low_scale
#print axioms StocGrowth119.all_scales
#print axioms StocGrowth119.fallback_scale
#print axioms StocGrowth119.lp_scale

import Check119.StocSize

namespace StocGrowth119
open Nat Finset StocSize119

def J (m n t : ℕ) := height m t + clog 2 n
def j (m n t : ℕ) := clog 2 (J m n t)
def start (m n t : ℕ) := 2*J m n t + 34 + 4*j m n t
def b (m n t w : ℕ) := width (height m t) (clog 2 (pick m n t w)) m
def E (m n t w : ℕ) := 2*J m n t + 48 + 6*j m n t + 2*b m n t w

theorem logs (m n t : ℕ) (hn : 2 ≤ n) :
    5 ≤ J m n t ∧ j m n t ≤ J m n t ∧ start m n t ≤ 16*J m n t := by
  have e : j m n t ≤ J m n t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    Nat.lt_two_pow_self.le
  have := Nat.clog_pos (by decide : 1 < 2) hn
  unfold start J at *
  unfold height at *
  omega

theorem ratio (m t : ℕ) (ht : 1 ≤ t) : m ≤ 2^(height m t)*t := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*m/t)
  have g := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.succ_le_succ (le_max_right 4 _)))
  rw [pow_succ',Nat.div_lt_iff_lt_mul ht,mul_assoc] at g
  exact (Nat.lt_of_mul_lt_mul_left g).le

theorem level (m n t : ℕ) (ht : 1 ≤ t) : L m n t ≤ J m n t + 6 := by
  have h := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) n) (ratio m t ht)
  have x : 64*n*m ≤ 2^(J m n t+6)*t := by
    rw [J,pow_add,pow_add]
    rw [mul_assoc 64]
    exact (Nat.mul_le_mul_left 64 h).trans (le_of_eq (by ring))
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  unfold up
  exact (Nat.div_le_iff_le_mul ht).mpr (by omega)

theorem choose_log (u t d : ℕ) (ht : 1 ≤ t) (e : 3*u ≤ 2^d*t) :
    u.choose t ≤ 2^(d*t) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ht (n:=t))
  refine (OADistance119.choose_power _ _).trans ?_
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left e _

theorem monomial_bound (u t D : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ D) (hu : u ≤ 5*D*t) :
    monomials u t ≤ 2^((4+1+Nat.clog 2 D)*t) := by
  let V := 5*D*t
  have half : t ≤ V/2 := by
    have a := Nat.mul_le_mul_right t (show 2 ≤ 5*D by omega)
    unfold V
    omega
  have z : 3*V ≤ 2^(4+Nat.clog 2 D)*t := by
    have w := Nat.le_pow_clog (by decide : 1 < 2) D
    rw [pow_add]
    unfold V
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have step (i : ℕ) (hi : i ∈ range (t+1)) : u.choose i ≤ 2^((4+Nat.clog 2 D)*t) :=
    (Nat.choose_le_choose i hu).trans ((OATransferMargin119.monotone_half
      (Nat.le_of_lt_succ (mem_range.mp hi)) half).trans (choose_log V t _ ht z))
  unfold monomials
  refine (sum_le_sum step).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ Nat.lt_two_pow_self).trans ?_
  rw [← pow_add]
  exact le_of_eq (by ring)

theorem copies_bound (n t M i : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (h : M ≤ 2^((5+i)*t)) :
    copies n t M ≤ 2^((25+4*i+clog 2 n)*t) := by
  have a : 4*3^t*M^4 ≤ 2^((24+4*i)*t) := by
    have z : 4*3^t ≤ 2^(4*t) := by
      rw [pow_mul]
      exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : t ≠ 0) 4)).trans
        (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _)
    refine (Nat.mul_le_mul z (Nat.pow_le_pow_left h 4)).trans ?_
    rw [← pow_mul,← pow_add]
    exact le_of_eq (by ring)
  have g : n^t ≤ 2^(clog 2 n*t) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  let y := (24+4*i+clog 2 n)*t
  have y1 : (24+4*i)*t ≤ y := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have y2 : clog 2 n*t ≤ y := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  rw [copies,mul_comm]
  refine (up_bounds _ _ (Nat.pow_pos (by omega : 0 < n))).2.trans ?_
  refine (Nat.add_le_add (a.trans (Nat.pow_le_pow_right (by decide) y1))
    (g.trans (Nat.pow_le_pow_right (by decide) y2))).trans ?_
  rw [← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold y; nlinarith)

theorem initial_bits (m n t : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) :
    initial m n t ≤ 2^(start m n t*t) := by
  have le := level m n t ht
  have d := (logs m n t hn).1
  have u : min m (2*L m n t*t) ≤ 5*J m n t*t :=
    (min_le_right _ _).trans (Nat.mul_le_mul_right _ (by omega))
  have M := monomial_bound _ _ _ ht (by omega : 1 ≤ J m n t) u
  have c := copies_bound n t _ _ ht hn M
  have a : clog 2 (m.choose t) ≤ (height m t+2)*t := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    apply choose_log _ _ _ ht
    rw [pow_add]
    have z := ratio m t ht
    nlinarith
  unfold initial
  dsimp only
  refine (Nat.mul_le_mul_left _ c).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have y := Nat.mul_le_mul_right t le
  unfold start j J at *
  nlinarith

theorem pick_bits (m n t w : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (hw : w ≤ fallback m n t) :
    clog 2 (pick m n t w) ≤ start m n t*t :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    ((picked _ _ _ _ hw).1.trans (initial_bits m n t ht hn))


theorem block_bits (t m T D h : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ D)
    (hh : 4 ≤ h) (hu : h ≤ D) (hT : T ≤ 16*D*t) :
    (block m t T h).choose t ≤ 2^((12 + 2*clog 2 D)*t) := by
  have w := width_pos hh T m
  have a : up T (width h T m) ≤ T+1 := by
    apply Nat.le_of_mul_le_mul_right _ w
    refine (up_bounds _ _ w).2.trans ?_
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ w) _
  have d : up T (width h T m)+t ≤ 18*D*t := by nlinarith
  apply choose_log _ _ _ ht
  refine (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hu) d)).trans ?_
  rw [pow_add,mul_comm 2 (clog 2 D),pow_mul]
  have e : 3*(64*D*(18*D*t)) = 3456*D^2*t := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide) _) 2))

theorem tag_bits (m t S D h : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ D) (hh : 4 ≤ h) (hu : h ≤ D)
    (hT : clog 2 S ≤ 16*D*t) :
    tags m t S h ≤ 2^((2*width h (clog 2 S) m + 14 + 2*clog 2 D)*t) := by
  let T := clog 2 S
  let v := width h T m
  let Q := 2^v
  let B := block m t T h
  have bb : t ≤ B := (Nat.le_add_left t (up T v)).trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 64*h))
  have q : 2 ≤ Q := Nat.le_self_pow (Nat.ne_of_gt (width_pos hh T m)) 2
  have e := rounded Q (4*B.choose t) q (Nat.mul_pos (by decide) (Nat.choose_pos bb))
  have c := block_bits t m T D h ht hd hh hu hT
  change Q^(t+clog Q (4*B.choose t)) ≤ 2^((2*v+14+2*clog 2 D)*t)
  rw [pow_add]
  refine (Nat.mul_le_mul_left _ e).trans ?_
  rw [← mul_assoc,← pow_succ]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)).trans ?_
  unfold Q
  rw [← pow_mul,show 4=2^(2:ℕ) by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem candidate_bits (m n t w : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (hw : w ≤ fallback m n t) :
    candidate m n t w ≤ 2^(E m n t w*t) := by
  have h := pick_bits m n t w ht hn hw
  obtain ⟨d,_,e⟩ := logs m n t hn
  have z := h.trans (Nat.mul_le_mul_right _ e)
  have a := tag_bits m t _ _ (height m t) ht (by omega : 1 ≤ J m n t)
    (le_max_left _ _) (Nat.le_add_right _ _) z
  refine (Nat.mul_le_mul ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h) a).trans ?_
  rw [← pow_add]
  unfold E start j b
  exact le_of_eq (by ring)

theorem excess (m n t w : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hn : 2 ≤ n) (hw : w ≤ fallback m n t) :
    E m n t w*m ≤ (2*J m n t+50+134*j m n t)*m + 8192*height m t*J m n t*t := by
  have h := (pick_bits m n t w ht hn hw).trans
    (Nat.mul_le_mul_right _ (logs m n t hn).2.2)
  have hu : clog 2 (height m t) ≤ j m n t :=
    Nat.clog_mono_right _ (Nat.le_add_right _ _)
  have v : b m n t w * m ≤ (64*j m n t+1)*m + 4096*height m t*J m n t*t := by
    unfold b width
    rw [max_mul]
    apply max_le
    · exact le_trans (Nat.mul_le_mul_right _ (by omega : 64*clog 2 (height m t) ≤
        64*j m n t+1)) (Nat.le_add_right _ _)
    refine (up_bounds _ _ (ht.trans hm)).2.trans ?_
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left (256*height m t) h) _).trans ?_
    nlinarith
  unfold E
  nlinarith


theorem cubic (h : ℕ) (hh : 32 ≤ h) : 40000*h^3 < 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have a : (h+1)^3 ≤ h^3*2 := by
      have b := Nat.pow_le_pow_left (show 4*(h+1) ≤ 5*h by omega) 3
      rw [mul_pow,mul_pow] at b
      nlinarith
    rw [pow_succ]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ a) (by rw [← mul_assoc]; omega)

theorem high (m t k : ℕ) (ht : 1 ≤ t) (h : 2^k*t ≤ m) : k ≤ height m t := by
  refine le_trans ?_ (le_max_right _ _)
  have u : 2^k ≤ 2*m/t := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  exact Nat.le_log_of_pow_le (by decide) u

theorem lower_ratio (m t : ℕ) (ht : 1 ≤ t) (hh : 32 ≤ height m t) :
    2^(height m t)*t ≤ 2*m := by
  unfold height at *
  have hl : 32 ≤ Nat.log 2 (2*m/t) := by omega
  have hz : 2*m/t ≠ 0 := by intro e; rw [e] at hl; simp at hl
  rw [max_eq_right (by omega : 4 ≤ Nat.log 2 (2*m/t))]
  exact (Nat.le_div_iff_mul_le ht).mp (Nat.pow_log_le_self _ hz)

theorem threshold (m t : ℕ) (ht : 1 ≤ t) (hh : 32 ≤ height m t) :
    20000 * height m t ^ 3 * t < m ∧ 512*height m t*t ≤ m := by
  have y := (Nat.mul_lt_mul_of_pos_right (cubic _ hh) ht).trans_le (lower_ratio m t ht hh)
  have x : 20000 * height m t ^ 3 * t < m := by
    rw [show 40000*height m t^3*t=2*(20000*height m t^3*t) by ring] at y
    omega
  exact ⟨x,(Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 512 ≤ 20000)
    (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans x.le⟩

theorem coarse (m n t w : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hn : 2 ≤ n) (hw : w ≤ fallback m n t) (cut : 512*height m t*t ≤ m) :
    E m n t w ≤ 202*J m n t := by
  obtain ⟨a,d,_⟩ := logs m n t hn
  apply Nat.le_of_mul_le_mul_right _ (ht.trans hm)
  refine (excess m n t w ht hm hn hw).trans ?_
  have z := Nat.mul_le_mul_right (16*J m n t) cut
  have z' := Nat.mul_le_mul_right m (show 2*J m n t+50+134*j m n t ≤ 186*J m n t by omega)
  nlinarith

theorem log_base (m n t : ℕ) (hn : 2 ≤ n) :
    J m n t ≤ 3*height m t*log 2 n := by
  have c : clog 2 n ≤ log 2 n + 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_pow_succ_log_self (by decide) n).le
  have k : 1 ≤ log 2 n := Nat.log_pos (by decide) hn
  have h : 1 ≤ height m t := by unfold height; omega
  unfold J
  nlinarith [Nat.le_mul_of_pos_right (height m t) k, Nat.le_mul_of_pos_left (log 2 n) h]

theorem gates (m n t w : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (_wl : n^t ≤ w)
    (hw : w ≤ fallback m n t) (hr : 2^32*t ≤ m) :
    512*height m t*t ≤ m ∧ (2*candidate m n t w^2)^(16*height m t^2) < n^m ∧
    output m n t w = candidate m n t w := by
  have hh := high _ _ _ ht hr
  obtain ⟨y,cut⟩ := threshold _ _ ht hh
  have hm : t ≤ m := (Nat.le_mul_of_pos_left t (by decide : 0 < 2^32)).trans hr
  have c := (coarse m n t w ht hm hn hw cut).trans (Nat.mul_le_mul_left _ (log_base m n t hn))
  have lp : 1 ≤ log 2 n := Nat.log_pos (by decide) hn
  have e : E m n t w*t*2+1 ≤ 1213*height m t*t*log 2 n := by
    have p : 1 ≤ height m t * t * log 2 n := Nat.mul_pos (Nat.mul_pos (by omega) ht) lp
    have k := Nat.mul_le_mul_right t c
    nlinarith
  have exponent : (E m n t w*t*2+1)*(16*height m t^2) < log 2 n*m := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ e) ?_
    have y' := Nat.mul_lt_mul_of_pos_left y lp
    exact lt_of_le_of_lt (by nlinarith [Nat.zero_le (height m t ^ 3 * t * log 2 n)] : 1213*height m t*t*log 2 n*(16*height m t^2) ≤
      log 2 n*(20000*height m t^3*t)) y'
  have ok : (2*candidate m n t w^2)^(16*height m t^2) < n^m := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (candidate_bits _ _ _ _ ht hn hw) 2)) _) ?_
    rw [← pow_mul,← _root_.pow_succ',← pow_mul]
    refine ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr exponent).trans_le ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  exact ⟨cut,ok,if_pos ⟨cut,ok⟩⟩


theorem small_log (x K : ℕ) (hk : 1 ≤ K) : clog 2 x ≤ K + x/K := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]
  exact (Nat.lt_mul_div_succ x hk).le.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le
    Nat.lt_two_pow_self)

def extra (s : ℕ) := s*50 + s*134*(268*s+1)

theorem log_error (x s : ℕ) : 2*s*(50+134*clog 2 x) ≤ 2*extra s + x := by
  have a := Nat.mul_le_mul_left (268*s+1) (small_log x (268*s+1) (by omega))
  have c := Nat.mul_div_le x (268*s+1)
  unfold extra
  nlinarith

theorem height_error (m t s : ℕ) (ht : 1 ≤ t) (hh : 32 ≤ height m t)
    (hs : s ≤ height m t) : 16384*s*height m t*t ≤ m := by
  have q : s*height m t ≤ height m t^3 := by
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [mul_assoc 16384]
  exact (Nat.mul_le_mul_right t (Nat.mul_le_mul (by decide : 16384 ≤ 20000) q)).trans
    (threshold _ _ ht hh).1.le

theorem sharp (m n t w s : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (hw : w ≤ fallback m n t) (hh : 32 ≤ height m t) (hs : s ≤ height m t) :
    E m n t w*s ≤ J m n t*(2*s+1) + extra s := by
  have u := Nat.mul_le_mul_left (2*s) (excess m n t w ht hm hn hw)
  have v := Nat.mul_le_mul_right m (log_error (J m n t) s)
  have z := Nat.mul_le_mul_right (J m n t) (height_error _ _ s ht hh hs)
  apply Nat.le_of_mul_le_mul_right _ (ht.trans hm)
  unfold j at u
  linarith

theorem base_high (m n t : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (hh : 32 ≤ height m t) :
    2^J m n t * t ≤ 4*n*m := by
  have w := Nat.mul_le_mul (lower_ratio _ _ ht hh) (rounded 2 n (by decide) (by omega))
  rw [J,pow_add,mul_right_comm]
  exact w.trans (le_of_eq (by ring))

theorem high_ratio (m n t w s : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n)
    (wl : n^t ≤ w) (hw : w ≤ fallback m n t) (hr : 2^(max 32 s)*t ≤ m) :
    output m n t w^s * t^((2*s+1)*t) ≤ ((2^extra s*4)*n*m)^((2*s+1)*t) := by
  have hr' : 2^32*t ≤ m := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))).trans hr
  have hm : t ≤ m := (Nat.le_mul_of_pos_left t (by decide : 0 < 2^32)).trans hr'
  have hh := high _ _ _ ht hr'
  have a := sharp m n t w s ht hm hn hw hh ((le_max_right _ _).trans (high _ _ _ ht hr))
  have e : output m n t w^s ≤ (2^extra s*(2^J m n t)^(2*s+1))^t := by
    rw [(gates m n t w ht hn wl hw hr').2.2]
    refine (Nat.pow_le_pow_left (candidate_bits _ _ _ _ ht hn hw) s).trans ?_
    rw [← pow_mul,mul_right_comm,← pow_mul 2 (J m n t),← pow_add,← pow_mul,add_comm (extra s)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ a)
  have u := Nat.mul_le_mul (Nat.le_self_pow (by omega : 2*s+1 ≠ 0) (2^extra s))
    (Nat.pow_le_pow_left (base_high _ _ _ ht hn hh) (2*s+1))
  refine (Nat.mul_le_mul_right _ e).trans ?_
  rw [pow_mul t,← mul_pow,pow_mul _ (2*s+1) t]
  refine Nat.pow_le_pow_left (le_trans ?_ (le_trans u ?_)) t
  · rw [mul_pow,mul_assoc]
  · rw [← mul_pow]
    exact le_of_eq (by ring)

theorem uniform (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m n t w : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n →
    n^t ≤ w → w ≤ fallback m n t →
    output m n t w^s * t^((2*s+1)*t) ≤ (C*n*m)^((2*s+1)*t) := by
  obtain ⟨C,hC,bound⟩ := bounded_ratio (2^(max 32 s)) s
  refine ⟨max C (2^extra s*4),hC.trans (le_max_left _ _),?_⟩
  intro m n t w ht hm hn wl hw
  rcases le_total m (2^(max 32 s)*t) with low|high'
  · refine (Nat.mul_le_mul_right _ (bound _ _ _ _ ht hm hn low wl hw)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_left _ _)) hm) _
  exact (high_ratio m n t w s ht hn wl hw high').trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))) _)

end StocGrowth119
#print axioms StocGrowth119.logs
#print axioms StocGrowth119.ratio
#print axioms StocGrowth119.level
#print axioms StocGrowth119.choose_log
#print axioms StocGrowth119.monomial_bound
#print axioms StocGrowth119.copies_bound
#print axioms StocGrowth119.initial_bits
#print axioms StocGrowth119.pick_bits
#print axioms StocGrowth119.block_bits
#print axioms StocGrowth119.tag_bits
#print axioms StocGrowth119.candidate_bits
#print axioms StocGrowth119.excess
#print axioms StocGrowth119.cubic
#print axioms StocGrowth119.high
#print axioms StocGrowth119.lower_ratio
#print axioms StocGrowth119.threshold
#print axioms StocGrowth119.coarse
#print axioms StocGrowth119.log_base
#print axioms StocGrowth119.gates
#print axioms StocGrowth119.small_log
#print axioms StocGrowth119.log_error
#print axioms StocGrowth119.height_error
#print axioms StocGrowth119.sharp
#print axioms StocGrowth119.base_high
#print axioms StocGrowth119.high_ratio
#print axioms StocGrowth119.uniform

import Check119.OATransferRank
import Check119.OADistanceBinomial
import Check119.OALevel

namespace StocSize119
open Finset

def smallPrimes (m n : ℕ) := n.primeFactors.filter (· < m)

def fallback (m n t : ℕ) :=
  n^t * ∏ p ∈ smallPrimes m n, p^(Nat.clog p (m.choose t) + 1)

theorem rounded (b x : ℕ) (hb : 2 ≤ b) (hx : 1 ≤ x) : b ^ Nat.clog b x ≤ b*x := by
  by_cases he : x = 1
  · subst x
    have h : Nat.clog b 1 ≤ 0 := (Nat.clog_le_iff_le_pow hb).mpr (by simp)
    simpa [Nat.eq_zero_of_le_zero h] using (show 1 ≤ b by omega)
  have h := Nat.pow_pred_clog_lt_self hb (show 1 < x by omega)
  have e : Nat.clog b x = (Nat.clog b x).pred + 1 := (Nat.succ_pred_eq_of_pos
    (Nat.clog_pos hb (by omega : 2 ≤ x))).symm
  calc
    _ = b * b ^ (Nat.clog b x).pred := by exact (congrArg (b ^ ·) e).trans (pow_succ' _ _)
    _ ≤ _ := Nat.mul_le_mul_left b h.le

theorem choose_le (m t : ℕ) : m.choose t ≤ 2^m := by
  by_cases h : t ≤ m
  · rw [← Nat.sum_range_choose]
    exact single_le_sum (f := fun i => m.choose i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le h))
  simp [Nat.choose_eq_zero_of_lt (by omega : m < t)]

theorem absorb (m n C : ℕ) (hn : 2 ≤ n) (hc : 1 ≤ C) :
    (∏ _p ∈ smallPrimes m n, C) ≤ C^C * n := by
  let s := smallPrimes m n
  have hu : (s.filter (· < C)).card ≤ C := by
    refine le_trans ?_ (card_range C).le
    exact card_le_card (fun i h => mem_range.mpr (mem_filter.mp h).2)
  have hl : (∏ _p ∈ s with ¬ _p < C, C) ≤ n := by
    refine (prod_le_prod' (g := fun p => p) (fun p hp => le_of_not_gt (mem_filter.mp hp).2)).trans ?_
    apply Nat.le_of_dvd (by omega)
    refine dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) ?_) (Nat.prod_primeFactors_dvd n)
    exact fun p h => (mem_filter.mp (mem_filter.mp h).1).1
  rw [← prod_filter_mul_prod_filter_not s (· < C) (fun _ => C)]
  exact Nat.mul_le_mul (by rw [prod_const]; exact Nat.pow_le_pow_right hc hu) hl

def primeCost (K : ℕ) := (2*K)^2 * 2^K

theorem prime_term (K m n t p : ℕ) (ht : 1 ≤ t) (htm : t ≤ m)
    (hr : m ≤ K*t) (hp : p ∈ smallPrimes m n) :
    p^(Nat.clog p (m.choose t) + 1) ≤ primeCost K ^ t := by
  obtain ⟨ph,pm⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primeFactors.mp ph).1.two_le
  have pp : p ≤ (2*K)^t := by
    rw [mul_comm,mul_pow]
    exact (pm.le.trans hr).trans (Nat.mul_le_mul (Nat.le_self_pow (by omega) K)
      Nat.lt_two_pow_self.le)
  rw [pow_succ',primeCost,mul_pow,← pow_mul,mul_comm 2 t,pow_mul]
  have cc : m.choose t ≤ (2^K)^t := by
    rw [← pow_mul]
    exact (choose_le m t).trans (Nat.pow_le_pow_right (by decide) hr)
  refine (Nat.mul_le_mul_left _ (rounded _ _ pr (Nat.choose_pos htm))).trans ?_
  rw [← mul_assoc,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul pp pp) cc

def loss (K s : ℕ) := (primeCost K ^ s) ^ (primeCost K ^ s)

theorem fallback_bound (K m n t s : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (hn : 2 ≤ n)
    (hr : m ≤ K*t) :
    fallback m n t ^ s ≤ (n^(s+1) * loss K s)^t := by
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro e; simp [e] at hr; omega)
  have hc : 1 ≤ primeCost K ^ s := Nat.pow_pos (by unfold primeCost; positivity)
  have hp := prod_le_prod' (s := smallPrimes m n) (g := fun _ => primeCost K ^ t)
    (fun p hp => prime_term K m n t p ht htm hr hp)
  rw [fallback,mul_pow]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp s)).trans ?_
  rw [← prod_pow,← pow_mul,mul_comm t s,pow_mul]
  simp_rw [← pow_mul,mul_comm t s,pow_mul]
  rw [prod_pow]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (absorb m n _ hn hc) t)).trans ?_
  rw [← mul_pow,loss,pow_succ]
  exact le_of_eq (by ring)

def up (x y : ℕ) := (x+y-1)/y

theorem up_bounds (x y : ℕ) (hy : 1 ≤ y) :
    x ≤ up x y * y ∧ up x y * y ≤ x + y := by
  have h := Nat.lt_mul_div_succ (x+y-1) hy
  have h' := Nat.mul_div_le (x+y-1) y
  unfold up
  rw [mul_comm]
  rw [Nat.mul_add, mul_one] at h
  omega

def width (h T m : ℕ) := max (64 * Nat.clog 2 h) (up (256*h*T) m)

theorem width_pos {h : ℕ} (hh : 4 ≤ h) (T m : ℕ) : 1 ≤ width h T m := by
  have := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ h)
  unfold width
  omega

theorem width_bounds (m t T h : ℕ) (ht : 1 ≤ t) (hh : 4 ≤ h)
    (hc : 512*h*t ≤ m) :
    256*h*T ≤ width h T m * m ∧
    width h T m * (t+1) ≤ T + 128 * Nat.clog 2 h * t := by
  have hm : 1 ≤ m := (show 1 ≤ 512*h*t by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) ht).trans hc
  have hp := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ h)
  obtain ⟨a,b⟩ := up_bounds (256*h*T) m hm
  refine ⟨a.trans (Nat.mul_le_mul_right m (le_max_right _ _)),?_⟩
  unfold width
  rcases le_total (up (256*h*T) m) (64*Nat.clog 2 h) with h1|h1
  · rw [max_eq_left h1]
    refine le_trans (Nat.mul_le_mul_left _ (by omega : t+1 ≤ 2*t)) ?_
    exact (le_of_eq (by ring : 64 * Nat.clog 2 h * (2*t) = 128 * Nat.clog 2 h * t)).trans
      (Nat.le_add_left _ _)
  rw [max_eq_right h1]
  have step : 256*h*(t+1) ≤ m :=
    (Nat.mul_le_mul_left _ (by omega : t+1 ≤ 2*t)).trans
      ((le_of_eq (by ring : 256*h*(2*t) = 512*h*t)).trans hc)
  have y : t+1 ≤ 128 * Nat.clog 2 h * t :=
    (show t+1 ≤ 2*t by omega).trans (Nat.mul_le_mul_right t (by omega))
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = up (256*h*T) m * m * (t+1) := by ring
    _ ≤ (256*h*T+m)*(t+1) := Nat.mul_le_mul_right _ b
    _ = T*(256*h*(t+1))+(t+1)*m := by ring
    _ ≤ T*m+(128*Nat.clog 2 h*t)*m := Nat.add_le_add (Nat.mul_le_mul_left T step)
      (Nat.mul_le_mul_right m y)
    _ = _ := by ring

def spanWidth (K : ℕ) := 64*(4+2*K)*(K+2)

def block (m t T h : ℕ) := 64*h*(up T (width h T m)+t)

theorem block_bound (K m t T h : ℕ) (ht : 1 ≤ t) (hh : 4 ≤ h) (hu : h ≤ 4+2*K)
    (hr : m ≤ K*t) (hc : 512*h*t ≤ m) : block m t T h ≤ spanWidth K * t := by
  have w := width_pos hh T m
  have y : T ≤ width h T m*m :=
    (Nat.le_mul_of_pos_left T (by omega : 0 < 256*h)).trans (width_bounds m t T h ht hh hc).1
  have a : up T (width h T m) ≤ m+1 := by
    apply Nat.le_of_mul_le_mul_right _ w
    refine (up_bounds _ _ w).2.trans ?_
    rw [add_mul,one_mul,mul_comm m]
    omega
  unfold block spanWidth
  rw [mul_assoc (64*(4+2*K)),add_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (by omega)

def tagCost (K : ℕ) := 2^(3 + 128 * Nat.clog 2 (4+2*K) + spanWidth K)

def tags (m t S h : ℕ) :=
  let T := Nat.clog 2 S
  let Q := 2 ^ width h T m
  Q ^ (t + Nat.clog Q (4 * (block m t T h).choose t))

theorem tags_bound (K m t S h : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ S) (hh : 4 ≤ h)
    (hu : h ≤ 4+2*K) (hr : m ≤ K*t) (hc : 512*h*t ≤ m) :
    S * tags m t S h ≤ S^2 * tagCost K ^ t := by
  let T := Nat.clog 2 S
  let w := width h T m
  let Q := 2 ^ w
  let B := block m t T h
  have b : t ≤ B := (Nat.le_add_left t (up T w)).trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 64*h))
  have q : 2 ≤ Q := Nat.le_self_pow (Nat.ne_of_gt (width_pos hh T m)) 2
  have pw : w*(t+1) ≤ T+128*Nat.clog 2 (4+2*K)*t :=
    (width_bounds m t T h ht hh hc).2.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ hu))) _)
  have qw : Q^(t+1) ≤ 2*S*2^(128*Nat.clog 2 (4+2*K)*t) := by
    unfold Q
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) pw).trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (rounded 2 S (by decide) hs)
  have c : B.choose t ≤ 2^(spanWidth K*t) := (choose_le _ _).trans
    (Nat.pow_le_pow_right (by decide) (block_bound K m t T h ht hh hu hr hc))
  have u := rounded Q (4*B.choose t) q (Nat.mul_pos (by decide) (Nat.choose_pos b))
  change S * Q^(t+Nat.clog Q (4*B.choose t)) ≤ _
  rw [pow_add]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)).trans ?_
  rw [← mul_assoc (Q^t),← pow_succ]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul qw (Nat.mul_le_mul_left _ c))).trans ?_
  rw [tagCost,← pow_mul,add_mul,add_mul,pow_add,pow_add]
  have e : 8 ≤ 2^(3*t) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 3 ≤ 3*t)
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ e)))
  exact le_of_eq (by ring)

def height (m t : ℕ) := max 4 (Nat.log 2 (2*m/t))

theorem height_bounds (K m t : ℕ) (hr : m ≤ K*t) :
    4 ≤ height m t ∧ height m t ≤ 4 + 2*K := by
  have le : 2*m/t ≤ 2*K := Nat.div_le_of_le_mul <| (Nat.mul_le_mul_left _ hr).trans
    (le_of_eq (by ring))
  have := Nat.log_le_self 2 (2*m/t)
  unfold height
  omega


def L (m n t : ℕ) := Nat.clog 2 (up (64*n*m) t)
def monomials (u t : ℕ) := ∑ j ∈ range (t+1), u.choose j
def copies (n t M : ℕ) := n^t * up (4*3^t*M^4) (n^t)
def initial (m n t : ℕ) :=
  let u := min m (2 * L m n t * t)
  let k := L m n t*t + Nat.clog 2 (m.choose t) + 1
  2^k * copies n t (monomials u t)

def baseCost (K : ℕ) := 2*(64*K+1) * (4*2^K)
def copyCost (K : ℕ) := 2 * (12*(2^K)^4)
def startCost (K : ℕ) := baseCost K * copyCost K

theorem initial_bound (K m n t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (hn : 2 ≤ n)
    (hr : m ≤ K*t) : initial m n t ≤ (startCost K * n^2)^t := by
  let u := min m (2 * L m n t * t)
  let M := monomials u t
  have nt : 1 ≤ n^t := Nat.pow_pos (by omega)
  have ut : t ≤ u := by
    have p : 2 ≤ up (64*n*m) t := by
      apply Nat.le_of_mul_le_mul_right _ ht
      exact (Nat.mul_le_mul (by omega : 2 ≤ 64*n) htm).trans (up_bounds _ _ ht).1
    have := Nat.clog_pos (by decide : 1 < 2) p
    unfold u L
    exact le_min htm (Nat.le_mul_of_pos_left _ (by omega))
  have ms : M ≤ (2^K)^t := by
    rw [← pow_mul]
    have um : u ≤ m := min_le_left _ _
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (um.trans hr))
    rw [← Nat.sum_range_choose]
    exact sum_le_sum_of_subset (range_mono (by omega))
  have cc : copies n t M ≤ (copyCost K*n)^t := by
    have c : 4*3^t*M^4 ≤ (12*(2^K)^4)^t := by
      rw [mul_pow,← pow_mul,mul_comm 4 t,pow_mul]
      have h4 : 4*3^t ≤ 12^t := by
        rw [show 12=4*3 by decide,mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      exact Nat.mul_le_mul h4 (Nat.pow_le_pow_left ms 4)
    have y : 1 ≤ (12*(2^K)^4)^t := by exact Nat.pow_pos (by positivity)
    rw [copies,mul_comm]
    refine (up_bounds _ _ nt).2.trans ?_
    rw [copyCost,mul_pow,mul_pow,mul_assoc (2^t)]
    have x := Nat.le_mul_of_pos_right ((12*(2^K)^4)^t) nt
    have z := Nat.le_mul_of_pos_left (n^t) y
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : t ≠ 0) 2))
    omega
  have q : 2^L m n t ≤ 2*(64*K+1)*n := by
    have x : up (64*n*m) t ≤ (64*K+1)*n := by
      apply Nat.le_of_mul_le_mul_right _ ht
      refine (up_bounds _ _ ht).2.trans ?_
      calc
        _ ≤ 64*n*(K*t)+n*t := Nat.add_le_add (Nat.mul_le_mul_left _ hr)
          (Nat.le_mul_of_pos_left _ (by omega))
        _ = _ := by ring
    have y : 1 ≤ up (64*n*m) t := by
      apply Nat.le_of_mul_le_mul_right _ ht
      exact (Nat.mul_le_mul (by omega : 1 ≤ 64*n) htm).trans (up_bounds _ _ ht).1
    rw [mul_assoc 2]
    exact (rounded _ _ (by decide : 2 ≤ 2) y).trans (Nat.mul_le_mul_left _ x)
  have k : 2^(L m n t*t + Nat.clog 2 (m.choose t) + 1) ≤ (baseCost K*n)^t := by
    rw [pow_succ,pow_add,pow_mul,mul_assoc]
    have h2 : 2^Nat.clog 2 (m.choose t)*2 ≤ (4*2^K)^t := by
      have z := (rounded 2 _ (by decide) (Nat.choose_pos htm)).trans
        (Nat.mul_le_mul_left 2 ((choose_le _ _).trans (Nat.pow_le_pow_right (by decide) hr)))
      refine (Nat.mul_le_mul_right 2 z).trans ?_
      rw [mul_pow,← pow_mul]
      refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : t ≠ 0) 4))
      exact le_of_eq (by ring)
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left q t) h2).trans ?_
    rw [← mul_pow,baseCost]
    exact le_of_eq (by ring)
  refine (Nat.mul_le_mul k cc).trans ?_
  rw [← mul_pow,startCost]
  exact le_of_eq (by ring)


/-- w is the number of distinct rows in the prime construction. -/
def pick (m n t w : ℕ) :=
  if m ≤ n*t ∧ fallback m n t ≤ initial m n t then w else initial m n t

def candidate (m n t w : ℕ) :=
  pick m n t w * tags m t (pick m n t w) (height m t)

def output (m n t w : ℕ) :=
  let h := height m t
  let N := candidate m n t w
  if 512*h*t ≤ m ∧ (2*N^2)^(16*h^2) < n^m then N else w

theorem picked (m n t w : ℕ) (hw : w ≤ fallback m n t) :
    pick m n t w ≤ initial m n t ∧ (m ≤ n*t → pick m n t w ≤ fallback m n t) := by
  unfold pick
  split
  · rename_i h
    exact ⟨hw.trans h.2,fun _ => hw⟩
  · rename_i h
    exact ⟨le_rfl,fun h1 => le_of_not_ge (fun h2 => h ⟨h1,h2⟩)⟩

theorem initial_lower (m n t : ℕ) (hn : 2 ≤ n) : n^t ≤ initial m n t := by
  unfold initial copies
  dsimp only
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  refine Nat.le_mul_of_pos_right _ ?_
  have a : 0 < monomials (min m (2 * L m n t * t)) t :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (by omega),by simp⟩
  have nt : 1 ≤ n^t := Nat.pow_pos (by omega)
  have b := (up_bounds (4*3^t*monomials (min m (2 * L m n t * t)) t^4) _ nt).1
  exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) b)

theorem picked_pos (m n t w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w) : 1 ≤ pick m n t w := by
  unfold pick
  split
  · exact hw
  exact (Nat.pow_pos (by omega : 0 < n)).trans_le (initial_lower m n t hn)

def overhead (K s : ℕ) := loss K (2*s) + (startCost K * K^2)^(2*s) + 1

theorem pick_bound (K m n t w s : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (hn : 2 ≤ n)
    (hr : m ≤ K*t) (hw : w ≤ fallback m n t) :
    pick m n t w ^ (2*s) ≤ (n^(2*s+1)*overhead K s)^t := by
  obtain ⟨a,b⟩ := picked m n t w hw
  by_cases e : m ≤ n*t
  · refine (Nat.pow_le_pow_left (b e) _).trans ((fallback_bound K m n t (2*s) ht htm hn hr).trans ?_)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by unfold overhead; omega)) _
  have nk : n ≤ K := le_of_not_ge (fun h => e (hr.trans (Nat.mul_le_mul_right _ h)))
  have c := a.trans ((initial_bound K m n t ht htm hn hr).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nk 2)) t))
  refine (Nat.pow_le_pow_left c _).trans ?_
  rw [← pow_mul,mul_comm t,pow_mul]
  exact Nat.pow_le_pow_left ((show (startCost K*K^2)^(2*s) ≤ overhead K s by unfold overhead; omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))) _

theorem bounded_ratio (K s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m n t w : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n → m ≤ K*t →
    n^t ≤ w → w ≤ fallback m n t →
    output m n t w ^ s ≤ (C*n)^((2*s+1)*t) := by
  let C := overhead K s * tagCost K ^ s
  have x : 1 ≤ overhead K s := by unfold overhead; omega
  have y : 1 ≤ tagCost K ^ s := Nat.pow_pos (Nat.pow_pos (by decide))
  refine ⟨C, Nat.mul_pos x y, ?_⟩
  intro m n t w ht htm hn hr wl wu
  have final : (n^(2*s+1)*overhead K s)^t * (tagCost K ^ s)^t ≤ (C*n)^((2*s+1)*t) := by
    rw [← mul_pow,pow_mul,mul_pow C n]
    exact Nat.pow_le_pow_left (by
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) C)) _
  obtain ⟨hh,hu⟩ := height_bounds K m t hr
  have wp : 1 ≤ w := (Nat.pow_pos (by omega : 0 < n)).trans_le wl
  unfold output
  dsimp only
  split
  · rename_i h
    have z := tags_bound K m t (pick m n t w) (height m t) ht
      (picked_pos m n t w hn wp) hh hu hr h.1
    refine (Nat.pow_le_pow_left z s).trans (le_trans ?_ final)
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm t s,pow_mul (tagCost K)]
    exact Nat.mul_le_mul_right _ (pick_bound K m n t w s ht htm hn hr wu)
  · refine (Nat.pow_le_pow_right wp (by omega : s ≤ 2*s)).trans
      ((Nat.pow_le_pow_left wu _).trans ((fallback_bound K m n t (2*s) ht htm hn hr).trans
        (le_trans ?_ final)))
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (show loss K (2*s) ≤ overhead K s by
      unfold overhead; omega)) _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos y))


theorem output_lower (m n t w : ℕ) (hn : 2 ≤ n) (hw : n^t ≤ w) :
    n^t ≤ output m n t w := by
  unfold output
  dsimp only
  split
  · unfold candidate
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide))))
    unfold pick
    split
    · exact hw
    exact initial_lower m n t hn
  exact hw

theorem absorb_cost (C n t N : ℕ) (hn : 2 ≤ n) (hN : n^t ≤ N) :
    (C*n^2)^t ≤ N^(C+2) := by
  have y : C ≤ n^C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ y) _).trans ?_
  rw [← pow_add,← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hN _

theorem bounded_work (K : ℕ) :
    ∃ D : ℕ, ∀ m n t w : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n → m ≤ K*t → n^t ≤ w →
    initial m n t ≤ output m n t w ^ D ∧ fallback m n t ≤ output m n t w ^ D := by
  refine ⟨max (startCost K) (loss K 1) + 2, ?_⟩
  intro m n t w ht htm hn hr hw
  have o := absorb_cost (max (startCost K) (loss K 1)) _ _ _ hn (output_lower m n t w hn hw)
  refine ⟨(initial_bound K m n t ht htm hn hr).trans (le_trans ?_ o),?_⟩
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _
  have f := fallback_bound K m n t 1 ht htm hn hr
  rw [pow_one,mul_comm (n^(1+1))] at f
  exact f.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_max_right _ _)) _).trans o)


/-- Both test families and the column alphabet are controlled by the candidate
row count, even before deciding whether the candidate will be returned. -/
theorem tag_work (S T b Q a B l h t d : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ S) (hh : 4 ≤ h)
    (hT : T = Nat.clog 2 S) (hb : 64*Nat.clog 2 h ≤ b) (hq : Q = 2^b)
    (ha : a = up T b) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t)) (hd : t ≤ d) :
    B.choose t ≤ B.choose l ∧ B.choose l ≤ Q^(d+a) ∧ Q^(d+a) ≤ 2*Q*(S*Q^d) := by
  have big : h^64 ≤ Q := by
    rw [hq]
    refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) h) _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have qpos : 0 < Q := by rw [hq]; exact Nat.pow_pos (by decide)
  obtain ⟨c,e⟩ := OATransferMargin119.test_count ht hh hB hl big
  refine ⟨c,e.trans (Nat.pow_le_pow_right qpos (by omega)),?_⟩
  have bp : 1 ≤ b := by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ h)
    omega
  have qa : Q^a ≤ 2*Q*S := by
    rw [hq,ha,← pow_mul,mul_comm]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (up_bounds T b bp).2).trans ?_
    rw [pow_add]
    have th : 2^T ≤ 2*S := hT ▸ rounded _ _ (by decide : 2 ≤ 2) hs
    exact (Nat.mul_le_mul_right _ th).trans (le_of_eq (by ring))
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ qa).trans (le_of_eq (by ring))

end StocSize119
#print axioms StocSize119.rounded
#print axioms StocSize119.choose_le
#print axioms StocSize119.absorb
#print axioms StocSize119.prime_term
#print axioms StocSize119.fallback_bound
#print axioms StocSize119.up_bounds
#print axioms StocSize119.width_pos
#print axioms StocSize119.width_bounds
#print axioms StocSize119.block_bound
#print axioms StocSize119.tags_bound
#print axioms StocSize119.height_bounds
#print axioms StocSize119.initial_bound
#print axioms StocSize119.picked
#print axioms StocSize119.initial_lower
#print axioms StocSize119.picked_pos
#print axioms StocSize119.pick_bound
#print axioms StocSize119.bounded_ratio
#print axioms StocSize119.output_lower
#print axioms StocSize119.absorb_cost
#print axioms StocSize119.bounded_work
#print axioms StocSize119.tag_work

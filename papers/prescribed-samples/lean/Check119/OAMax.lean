import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
open Finset

namespace OAMax119
variable {α : Type} [DecidableEq α]

def e (S : Finset α) (q : α → ℤ) (t : ℕ) : ℤ :=
  ∑ T ∈ S.powersetCard t, ∏ i ∈ T, q i

def signed (q : α → ℤ) (H : Finset α) (i : α) : ℤ :=
  if i ∈ H then -1 else q i

omit [DecidableEq α] in
theorem e_pos (S : Finset α) (q : α → ℤ) (t : ℕ) (hq : ∀ i ∈ S, 1 ≤ q i)
    (ht : t ≤ S.card) : 0 < e S q t := by
  apply sum_pos _ (powersetCard_nonempty.mpr ht)
  intro T hT
  exact prod_pos fun i hi => hq _ ((mem_powersetCard.mp hT).1 hi)

private theorem abs_digit (q : α → ℤ) (H : Finset α) (i : α) (hi : 1 ≤ q i) :
    0 < |signed q H i| ∧ |signed q H i| ≤ q i := by
  unfold signed
  split
  · simpa
  · rw [abs_of_pos hi]
    exact ⟨hi,le_rfl⟩

theorem term_bound (S : Finset α) (q : α → ℤ) (H : Finset α)
    (hq : ∀ i ∈ S, 1 ≤ q i) :
    |∏ i ∈ S, signed q H i| ≤ ∏ i ∈ S, q i := by
  rw [abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i hi => (abs_digit q H i (hq i hi)).2)

theorem term_eq (S : Finset α) (q : α → ℤ) (H : Finset α)
    (hq : ∀ i ∈ S, 1 ≤ q i) :
    |∏ i ∈ S, signed q H i| = ∏ i ∈ S, q i ↔ ∀ i ∈ S, i ∈ H → q i = 1 := by
  rw [abs_prod]
  constructor
  · intro he i hi hH
    by_contra hn
    have lt : |signed q H i| < q i := by
      simp only [signed,if_pos hH,abs_neg,abs_one]
      exact lt_of_le_of_ne (hq i hi) (Ne.symm hn)
    exact (prod_lt_prod (fun j hj => (abs_digit q H j (hq j hj)).1)
      (fun j hj => (abs_digit q H j (hq j hj)).2) ⟨i,hi,lt⟩).ne he
  · intro h
    refine prod_congr rfl fun i hi => ?_
    by_cases hH : i ∈ H
    · simp [signed,hH,h i hi hH]
    · simp [signed,hH,abs_of_pos (show 0 < q i from hq i hi)]

theorem abs_bound (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) : |e S (signed q H) t| ≤ e S q t := by
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T ht =>
    term_bound T q H (fun i hi => hq i ((mem_powersetCard.mp ht).1 hi)))

theorem same_sign (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) (ht : t ≤ S.card)
    (he : |e S (signed q H) t| = e S q t) :
    (∀ T ∈ S.powersetCard t, (∏ i ∈ T, signed q H i) = ∏ i ∈ T, q i) ∨
    (∀ T ∈ S.powersetCard t, (∏ i ∈ T, signed q H i) = -(∏ i ∈ T, q i)) := by
  have both (T) (h : T ∈ S.powersetCard t) :=
    abs_le.mp (term_bound T q H (fun i hi => hq i ((mem_powersetCard.mp h).1 hi)))
  rcases (abs_eq (e_pos S q t hq ht).le).mp he with p|n
  · exact Or.inl ((sum_eq_sum_iff_of_le fun T h => (both T h).2).mp p)
  · right
    have h := (sum_eq_sum_iff_of_le fun T h => (both T h).1).mp
      (by rw [sum_neg_distrib]; exact n.symm)
    exact fun T hT => (h T hT).symm

private theorem exchange (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) (ht : 1 ≤ t) (hs : t < S.card)
    (he : |e S (signed q H) t| = e S q t) (i : α) (hi : i ∈ H) (his : i ∈ S)
    (j : α) (hj : j ∉ H) (hjs : j ∈ S) : False := by
  have ne : j ≠ i := by rintro rfl; contradiction
  have bound : t-1 ≤ ((S.erase i).erase j).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hjs⟩),card_erase_of_mem his]
    omega
  obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr bound
  obtain ⟨sub,cu⟩ := mem_powersetCard.mp hU
  have sub' : U ⊆ S := sub.trans ((erase_subset ..).trans (erase_subset ..))
  have ni : i ∉ U := fun h => notMem_erase i S (mem_erase.mp (sub h)).2
  have nj : j ∉ U := fun h => notMem_erase j (S.erase i) (sub h)
  have ti : insert i U ∈ S.powersetCard t :=
    mem_powersetCard.mpr ⟨insert_subset his sub',by rw [card_insert_of_notMem ni]; omega⟩
  have tj : insert j U ∈ S.powersetCard t :=
    mem_powersetCard.mpr ⟨insert_subset hjs sub',by rw [card_insert_of_notMem nj]; omega⟩
  have pi : 0 < ∏ r ∈ insert i U, q r :=
    prod_pos fun r hr => hq r ((mem_powersetCard.mp ti).1 hr)
  have pj : 0 < ∏ r ∈ insert j U, q r :=
    prod_pos fun r hr => hq r ((mem_powersetCard.mp tj).1 hr)
  have ei : signed q H i = -1 := if_pos hi
  have ej : signed q H j = q j := if_neg hj
  have qj : 0 < q j := hq j hjs
  rcases same_sign S q H t hq hs.le he with h|h
  · rw [← h _ ti,prod_insert ni,ei,neg_one_mul] at pi
    rw [← h _ tj,prod_insert nj,ej] at pj
    exact (mul_neg_of_pos_of_neg qj (neg_pos.mp pi)).not_ge pj.le
  · have a := h _ ti
    have b := h _ tj
    rw [prod_insert ni,ei,neg_one_mul] at a
    rw [prod_insert nj,ej] at b
    rw [← neg_injective a] at pi
    have := mul_pos qj pi; omega

theorem all_sign (S : Finset α) (q : α → ℤ) (t : ℕ)
    (ones : ∀ i ∈ S, q i = 1) :
    e S (signed q S) t = (-1 : ℤ)^t * e S q t := by
  unfold e
  rw [mul_sum]
  apply sum_congr rfl
  intro T hT
  obtain ⟨sub,ht⟩ := mem_powersetCard.mp hT
  have one : (∏ i ∈ T, q i) = 1 := prod_eq_one fun i hi => ones _ (sub hi)
  rw [one,mul_one,← ht,← prod_const]
  exact prod_congr rfl fun i hi => if_pos (sub hi)

theorem abs_eq_iff (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) (hH : H ⊆ S) (ht : 1 ≤ t) (hs : t < S.card) :
    |e S (signed q H) t| = e S q t ↔
    H = ∅ ∨ H = S ∧ (∀ i ∈ S, q i = 1) := by
  have ep := e_pos S q t hq hs.le
  constructor
  · intro he
    by_cases hn : H = ∅
    · exact Or.inl hn
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    have eq : H = S := by
      apply Subset.antisymm hH
      intro j hj
      exact Classical.byContradiction fun nj => exchange S q H t hq ht hs he i hi (hH hi) j nj hj
    subst H
    refine Or.inr ⟨rfl,?_⟩
    intro j hj
    have le : t-1 ≤ (S.erase j).card := by rw [card_erase_of_mem hj]; omega
    obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr le
    obtain ⟨sub,cu⟩ := mem_powersetCard.mp hU
    have nj : j ∉ U := fun h => notMem_erase j S (sub h)
    have tj : insert j U ∈ S.powersetCard t :=
      mem_powersetCard.mpr ⟨insert_subset hj (sub.trans (erase_subset ..)),
        by rw [card_insert_of_notMem nj]; omega⟩
    have pos : 0 < ∏ i ∈ insert j U, q i :=
      prod_pos fun i hi => hq i ((mem_powersetCard.mp tj).1 hi)
    apply (term_eq _ q S (fun i hi => hq i ((mem_powersetCard.mp tj).1 hi))).mp _
      j (mem_insert_self ..) hj
    exact (abs_eq pos.le).mpr ((same_sign S q S t hq hs.le he).imp (fun e => e _ tj) (fun e => e _ tj))
  · rintro (rfl|⟨rfl,h⟩)
    · rw [show signed q ∅ = q by funext i; simp [signed],abs_of_pos ep]
    · rw [all_sign _ _ _ h,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos ep]

theorem max_iff (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) (hH : H ⊆ S) (ht : 1 ≤ t) (hs : t < S.card) :
    e S (signed q H) t = e S q t ↔
    H = ∅ ∨ H = S ∧ (∀ i ∈ S, q i = 1) ∧ Even t := by
  have ep := e_pos S q t hq hs.le
  constructor
  · intro he
    rcases (abs_eq_iff _ _ _ _ hq hH ht hs).mp (by rw [he,abs_of_pos ep]) with h|⟨rfl,h⟩
    · exact Or.inl h
    refine Or.inr ⟨rfl,h,?_⟩
    rcases Nat.even_or_odd t with ev|od
    · exact ev
    rw [all_sign _ _ _ h,od.neg_one_pow,neg_one_mul] at he
    omega
  · rintro (rfl|⟨rfl,h,ev⟩)
    · rw [show signed q ∅ = q by funext i; simp [signed]]
    · rw [all_sign _ _ _ h,ev.neg_one_pow,one_mul]

theorem min_iff (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) (hH : H ⊆ S) (ht : 1 ≤ t) (hs : t < S.card) :
    e S (signed q H) t = -e S q t ↔
    H = S ∧ (∀ i ∈ S, q i = 1) ∧ Odd t := by
  have ep := e_pos S q t hq hs.le
  constructor
  · intro he
    rcases (abs_eq_iff _ _ _ _ hq hH ht hs).mp (by rw [he,abs_neg,abs_of_pos ep]) with h|⟨rfl,h⟩
    · subst H; rw [show signed q ∅ = q by funext i; simp [signed]] at he; omega
    refine ⟨rfl,h,?_⟩
    rcases Nat.even_or_odd t with ev|od
    · rw [all_sign _ _ _ h,ev.neg_one_pow,one_mul] at he
      omega
    exact od
  · rintro ⟨rfl,h,od⟩
    rw [all_sign _ _ _ h,od.neg_one_pow,neg_one_mul]

theorem e_insert (S : Finset α) (q : α → ℤ) (t : ℕ) (i : α) (hi : i ∉ S) :
    e (insert i S) q (t+1) = e S q (t+1) + q i * e S q t := by
  have ni (T : Finset α) {m : ℕ} (hT : T ∈ S.powersetCard m) : i ∉ T :=
    fun he => hi ((mem_powersetCard.mp hT).1 he)
  have dis : Disjoint (S.powersetCard (t+1)) ((S.powersetCard t).image (insert i)) := by
    rw [disjoint_left]
    intro T h h'
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h'
    exact ni _ h (mem_insert_self ..)
  have inj : Set.InjOn (insert i) (S.powersetCard t : Set (Finset α)) := by
    intro T hT U hU eq
    simpa only [erase_insert (ni T hT),erase_insert (ni U hU)] using
      congrArg (fun R : Finset α => R.erase i) eq
  unfold e
  rw [powersetCard_succ_insert hi,sum_union dis,sum_image inj,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun T hT => prod_insert (ni _ hT))

def kernel (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ) : ℤ :=
  ∑ n ∈ range (t+1), e S (signed q H) n

theorem omit_diff (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (j : α) (hj : j ∈ S) (hh : j ∈ H) :
    kernel S q H t = e (S.erase j) (signed q (H.erase j)) t := by
  have cut (n : ℕ) : e (S.erase j) (signed q (H.erase j)) n =
      e (S.erase j) (signed q H) n := by
    apply sum_congr rfl
    intro T ht
    apply prod_congr rfl
    intro i hi
    have ne := (mem_erase.mp ((mem_powersetCard.mp ht).1 hi)).1
    simp [signed,ne]
  rw [cut]
  unfold kernel
  induction t with
  | zero => simp [e]
  | succ t ih =>
    have step := e_insert (S.erase j) (signed q H) t j (notMem_erase _ _)
    rw [insert_erase hj,show signed q H j = -1 from if_pos hh,neg_one_mul] at step
    rw [sum_range_succ,ih,step]
    omega

theorem erase_compare (S : Finset α) (q : α → ℤ) (t : ℕ) (hq : ∀ i ∈ S, 1 ≤ q i)
    (ht : 1 ≤ t) (hs : t < S.card) (i j : α) (hi : i ∈ S) (hj : j ∈ S) :
    e (S.erase i) q t ≤ e (S.erase j) q t ↔ q j ≤ q i := by
  by_cases h : i = j
  · simp [h]
  let U := (S.erase j).erase i
  have i' : i ∉ U := notMem_erase _ _
  have j' : j ∉ U := fun h => notMem_erase j S (mem_erase.mp h).2
  have ei : insert i U = S.erase j := insert_erase (mem_erase.mpr ⟨h,hi⟩)
  have ej : insert j U = S.erase i := by
    unfold U
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨Ne.symm h,hj⟩)]
  cases t with
  | zero => omega
  | succ t =>
    have sub : U ⊆ S := (erase_subset ..).trans (erase_subset ..)
    have bound : t ≤ U.card := by
      unfold U
      rw [card_erase_of_mem (mem_erase.mpr ⟨h,hi⟩),card_erase_of_mem hj]
      omega
    have pos := e_pos U q t (fun k hk => hq k (sub hk)) bound
    rw [← ej,← ei,e_insert _ _ _ _ j',e_insert _ _ _ _ i',add_le_add_iff_left,
      mul_le_mul_iff_left₀ pos]

private theorem erase_iff {S H : Finset α} {j : α} (h : H ⊆ S) (hj : j ∈ H) :
    (H.erase j = ∅ ↔ H = {j}) ∧ (H.erase j = S.erase j ↔ H = S) := by
  constructor
  · exact ⟨fun he => by rw [← insert_erase hj,he]; rfl,fun he => by simp [he]⟩
  · exact ⟨fun he => by rw [← insert_erase hj,he,insert_erase (h hj)],fun he => by rw [he]⟩

theorem kernel_extremes (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) (hH : H ⊆ S) (ht : 1 ≤ t) (hs : t+1 < S.card)
    (m j : α) (hm : m ∈ S) (hj : j ∈ H) (small : q m ≤ q j) :
    |kernel S q H t| ≤ e (S.erase m) q t ∧
    (kernel S q H t = e (S.erase m) q t ↔ q j = q m ∧
      (H = {j} ∨ H = S ∧ (∀ i ∈ S.erase j, q i = 1) ∧ Even t)) ∧
    (kernel S q H t = -e (S.erase m) q t ↔ q j = q m ∧
      H = S ∧ (∀ i ∈ S.erase j, q i = 1) ∧ Odd t) := by
  have js := hH hj
  have adj := erase_compare S q t hq ht (by omega)
  have cmp := (adj j m js hm).mpr small
  have eq : e (S.erase j) q t = e (S.erase m) q t ↔ q j = q m :=
    ⟨fun e => le_antisymm ((adj m j hm js).mp e.ge) small,
     fun e => le_antisymm cmp ((adj m j hm js).mpr e.le)⟩
  have sub : H.erase j ⊆ S.erase j := erase_subset_erase j hH
  have hq' (i : α) (hi : i ∈ S.erase j) := hq i (mem_erase.mp hi).2
  have ht' : t < (S.erase j).card := by rw [card_erase_of_mem js]; omega
  rw [omit_diff S q H t j js hj]
  have le := abs_bound (S.erase j) q (H.erase j) t hq'
  have pos := max_iff _ _ _ _ hq' sub ht ht'
  have neg := min_iff _ _ _ _ hq' sub ht ht'
  rw [(erase_iff hH hj).1,(erase_iff hH hj).2] at pos
  rw [(erase_iff hH hj).2] at neg
  rw [← pos,← neg,← eq]
  have both := abs_le.mp le
  refine ⟨le.trans cmp,?_,?_⟩ <;> constructor <;> intro h <;> omega

theorem singleton_value (S : Finset α) (q : α → ℤ) (t : ℕ) (j : α) (hj : j ∈ S) :
    kernel S q {j} t = e (S.erase j) q t := by
  rw [omit_diff S q {j} t j hj (mem_singleton_self _),erase_singleton,
    show signed q ∅ = q by funext i; simp [signed]]

theorem endpoint_value (S : Finset α) (q : α → ℤ) (H : Finset α) (hH : H ⊆ S)
    (hne : H.Nonempty) :
    kernel S q H (S.card-1) = -(∏ i ∈ S, signed q H i) := by
  obtain ⟨j,hj⟩ := hne
  have js := hH hj
  rw [omit_diff S q H _ j js hj,← card_erase_of_mem js,e,powersetCard_self,sum_singleton,
      ← mul_prod_erase _ _ js,show signed q H j = -1 from if_pos hj,neg_one_mul,neg_neg]
  refine prod_congr rfl fun i hi => ?_
  simp [signed,(mem_erase.mp hi).1]

theorem endpoint_sign (S : Finset α) (q : α → ℤ) (H : Finset α) (hH : H ⊆ S) :
    (∏ i ∈ S, signed q H i) = (-1 : ℤ)^H.card * ∏ i ∈ S \ H, q i := by
  rw [← prod_sdiff hH,mul_comm]
  congr 1
  · rw [← prod_const]
    exact prod_congr rfl fun i hi => if_pos hi
  · exact prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2

theorem endpoint_abs (S : Finset α) (q : α → ℤ) (H : Finset α)
    (hq : ∀ i ∈ S, 1 ≤ q i) (hH : H ⊆ S) :
    |∏ i ∈ S, signed q H i| = (∏ i ∈ S, q i) ↔ ∀ i ∈ H, q i = 1 := by
  rw [term_eq S q H hq]
  exact ⟨fun h i hi => h i (hH hi) hi,fun h i _ hi => h i hi⟩

/-- R lists the coordinates not yet reconstructed. H changes at least one
member j of R. The comparison is over all changes touching R. -/
theorem peak_iff (S : Finset α) (q : α → ℤ) (H R : Finset α) (t : ℕ)
    (hq : ∀ i ∈ S, 1 ≤ q i) (hH : H ⊆ S) (hR : R ⊆ S)
    (ht : 1 ≤ t) (hs : t+1 < S.card) (j : α) (hj : j ∈ H ∩ R) :
    (∀ K ⊆ S, (K ∩ R).Nonempty → kernel S q K t ≤ kernel S q H t) ↔
      (∀ i ∈ R, q j ≤ q i) ∧
        (H = {j} ∨ H = S ∧ (∀ i ∈ S.erase j, q i = 1) ∧ Even t) := by
  obtain ⟨jh,jr⟩ := mem_inter.mp hj
  have js := hH jh
  obtain ⟨bound,pos,_⟩ := kernel_extremes S q H t hq hH ht hs j j js jh le_rfl
  have upp := (abs_le.mp bound).2
  constructor
  · intro high
    have attain (i : α) (hi : i ∈ R) : e (S.erase i) q t ≤ kernel S q H t := by
      rw [← singleton_value S q t i (hR hi)]
      exact high {i} (singleton_subset_iff.mpr (hR hi))
        ⟨i,mem_inter.mpr ⟨mem_singleton_self _,hi⟩⟩
    exact ⟨fun i hi => (erase_compare S q t hq ht (by omega) i j (hR hi) js).mp
      ((attain i hi).trans upp),(pos.mp (upp.antisymm (attain j jr))).2⟩
  · rintro ⟨lo,h⟩ K hK ⟨i,hI⟩
    obtain ⟨ik,ir⟩ := mem_inter.mp hI
    rw [pos.mpr ⟨rfl,h⟩]
    exact (abs_le.mp (kernel_extremes S q K t hq hK ht hs j i js ik (lo _ ir)).1).2

omit [DecidableEq α] in
theorem e_neg (S : Finset α) (q : α → ℤ) (t : ℕ) :
    e S (fun i => -q i) t = (-1 : ℤ)^t * e S q t := by
  unfold e
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [← (mem_powersetCard.mp hT).2,← prod_const,← prod_mul_distrib]
  simp

/-- Across fibres of a single exceptional coordinate, complementing the
binary symbols on one side has the exact parity sign. -/
theorem complement_sign (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ)
    (j : α) (hj : j ∈ S) (hH : j ∈ H) (binary : ∀ i ∈ S.erase j, q i = 1) :
    kernel S q (insert j (S \ H)) t = (-1 : ℤ)^t * kernel S q H t := by
  rw [omit_diff _ _ _ _ j hj (mem_insert_self ..),omit_diff _ _ _ _ j hj hH,← e_neg]
  apply sum_congr rfl
  intro T hT
  apply prod_congr rfl
  intro i hi
  have mem := (mem_powersetCard.mp hT).1 hi
  obtain ⟨ne,his⟩ := mem_erase.mp mem
  by_cases h : i ∈ H <;> simp [signed,h,ne,his,binary i mem]


theorem kernel_sum (S : Finset α) (q : α → ℤ) (H : Finset α) (t : ℕ) :
    kernel S q H t = ∑ T ∈ S.powerset with T.card ≤ t, ∏ i ∈ T, signed q H i := by
  let U := S.powerset.filter (fun T => T.card ≤ t)
  have map : ∀ T ∈ U, T.card ∈ range (t+1) := by
    intro T ht
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
  rw [← sum_fiberwise_of_maps_to map (fun T => ∏ i ∈ T, signed q H i)]
  apply sum_congr rfl
  intro n hn
  have le : n ≤ t := Nat.le_of_lt_succ (mem_range.mp hn)
  have eq : S.powersetCard n = U.filter (fun T => T.card = n) := by
    ext T
    simp only [U,mem_filter,mem_powerset,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [e,eq]

end OAMax119
#print axioms OAMax119.abs_bound
#print axioms OAMax119.abs_eq_iff
#print axioms OAMax119.max_iff
#print axioms OAMax119.min_iff
#print axioms OAMax119.kernel_sum
#print axioms OAMax119.omit_diff
#print axioms OAMax119.erase_compare
#print axioms OAMax119.kernel_extremes
#print axioms OAMax119.singleton_value
#print axioms OAMax119.peak_iff
#print axioms OAMax119.complement_sign
#print axioms OAMax119.endpoint_value
#print axioms OAMax119.endpoint_sign
#print axioms OAMax119.endpoint_abs

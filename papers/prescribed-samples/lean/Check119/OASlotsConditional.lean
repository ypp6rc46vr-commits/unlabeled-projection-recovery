import Check119.OASlots
import Mathlib.Data.Rat.Cast.Order

namespace OASlots119
open Finset
variable {V D : Type} [DecidableEq V] [DecidableEq D]
    {C : Finset (Equiv.Perm V)} {R : Finset V} {L : V → D} {c : D → ℕ} {x y : V}

theorem Remaining.count_one (h : Remaining C R L c) (hx : x ∈ R) (d : D) :
    (C.filter fun π => L (π x) = d).card * R.card = C.card * c d := by
  let f (π : Equiv.Perm V) (i : V) : ℕ := if L (π i) = d then 1 else 0
  have row (π : Equiv.Perm V) (hπ : π ∈ C) : ∑ i ∈ R, f π i = c d := by
    simp [f,sum_boole,h.counts π hπ]
  have col (i : V) (hi : i ∈ R) :
      ∑ π ∈ C, f π i = (C.filter fun π => L (π x) = d).card := by
    simpa [f,sum_boole] using h.swap_sum hx hi (fun π => f π x)
  have H := sum_comm (s := C) (t := R) (f := f)
  rw [sum_eq_card_nsmul row,sum_eq_card_nsmul col,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at H
  exact (mul_comm _ _).trans H.symm

variable [AddCommGroup D]

theorem Remaining.count_pair [Fintype D] (h : Remaining C R L c) (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (η : D) :
    (C.filter fun π => L (π x) - L (π y) = η).card * (R.card * (R.card - 1)) =
    C.card * ∑ a, c a * (c (a-η) - if η = 0 then 1 else 0) := by
  let g (a : D) : ℕ := c (a-η) - if η = 0 then 1 else 0
  rw [mul_comm R.card,← mul_assoc,h.pair_step hx hy hne η]
  rw [← sum_fiberwise C (fun π => L (π x)) (fun π => g (L (π x))),sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  have r (π : Equiv.Perm V) (hπ : π ∈ C.filter (fun u => L (u x) = a)) :
      g (L (π x)) = g a := congrArg g (mem_filter.mp hπ).2
  rw [sum_eq_card_nsmul r,Nat.nsmul_eq_mul,mul_right_comm,h.count_one hx,mul_assoc]

section History
variable [Fintype V]

/-- All slot permutations consistent with the labels outside R. -/
def compatible (L : V → D) (R : Finset V) (b : V → D) :=
  univ.filter (fun π : Equiv.Perm V => ∀ i, i ∉ R → L (π i) = b i)

def leftCount (L : V → D) (R : Finset V) (b : V → D) (d : D) :=
  (univ.filter fun i => L i = d).card - (Rᶜ.filter fun i => b i = d).card

omit [AddCommGroup D] in
theorem history_remaining (L : V → D) (R : Finset V) (b : V → D) :
    Remaining (compatible L R b) R L (leftCount L R b) := by
  constructor
  · intro π hπ x hx y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    have hix : i ≠ x := fun e => hi (e.symm ▸ hx)
    have hiy : i ≠ y := fun e => hi (e.symm ▸ hy)
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hix hiy]
    exact (mem_filter.mp hπ).2 i hi
  intro π hπ d
  let f (i : V) : ℕ := if L (π i) = d then 1 else 0
  have out : ∑ i ∈ Rᶜ, f i = (Rᶜ.filter fun i => b i = d).card := by
    have e (i : V) (hi : i ∈ Rᶜ) : f i = if b i = d then 1 else 0 := by
      unfold f
      rw [(mem_filter.mp hπ).2 i (mem_compl.mp hi)]
    rw [sum_congr rfl e,sum_boole,Nat.cast_id]
  have tot : ∑ i, f i = (univ.filter fun i => L i = d).card := by
    unfold f
    rw [Equiv.sum_comp π (fun i => if L i = d then (1 : ℕ) else 0),sum_boole,Nat.cast_id]
  have E := sum_add_sum_compl R f
  rw [out,tot] at E
  simp only [f,sum_boole,Nat.cast_id] at E
  unfold leftCount
  omega
end History

theorem ratio {N T M r : ℕ} (hM : 0 < M) (hr : 0 < r) (h : N * r = M * T) :
    (N : ℚ) / M = (T : ℚ) / r := by
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hr.ne')).mpr
  rw [← Nat.cast_mul,← Nat.cast_mul,h,Nat.mul_comm]

def probability (C : Finset (Equiv.Perm V)) (L : V → D) (x y : V) (η : D) : ℚ :=
  ((C.filter fun π => L (π x) - L (π y) = η).card : ℚ) / C.card

theorem Remaining.pair_prob [Fintype D] (h : Remaining C R L c) (hC : C.Nonempty)
    (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) (η : D) :
    probability C L x y η =
    (∑ a, (c a : ℚ) * ((c (a-η) : ℚ) - if η = 0 then 1 else 0)) /
      ((R.card : ℚ) * (R.card - 1 : ℚ)) := by
  have hr : 1 < R.card := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
  have pos : 0 < R.card * (R.card - 1) := Nat.mul_pos (by omega) (by omega)
  unfold probability
  rw [ratio (card_pos.mpr hC) pos (h.count_pair hx hy hne η),Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ R.card by omega),Nat.cast_one,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [Nat.cast_mul]
  by_cases he : η = 0
  · subst η
    by_cases ha : c a = 0
    · simp [ha]
    · simp [Nat.cast_sub (show 1 ≤ c a by omega)]
  · simp [he]

omit [AddCommGroup D] in
theorem Remaining.one_prob (h : Remaining C R L c) (hC : C.Nonempty)
    (hx : x ∈ R) (d : D) :
    ((C.filter fun π => L (π x) = d).card : ℚ) / C.card = (c d : ℚ) / R.card :=
  ratio (card_pos.mpr hC) (card_pos.mpr ⟨x,hx⟩) (h.count_one hx d)

theorem Remaining.known_left (h : Remaining C R L c) (hC : C.Nonempty)
    (hy : y ∈ R) {a : D} (hx : ∀ π ∈ C,L (π x) = a) (η : D) :
    probability C L x y η = (c (a-η) : ℚ) / R.card := by
  unfold probability
  rw [← h.one_prob hC hy]
  have eq (π : Equiv.Perm V) (hπ : π ∈ C) : L (π x) - L (π y) = η ↔ L (π y) = a - η := by
    rw [hx π hπ,sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]
  rw [filter_congr eq]

theorem Remaining.known_right (h : Remaining C R L c) (hC : C.Nonempty)
    (hx : x ∈ R) {a : D} (hy : ∀ π ∈ C,L (π y) = a) (η : D) :
    probability C L x y η = (c (η+a) : ℚ) / R.card := by
  unfold probability
  rw [← h.one_prob hC hx]
  have eq (π : Equiv.Perm V) (hπ : π ∈ C) : L (π x) - L (π y) = η ↔ L (π x) = η + a := by
    rw [hy π hπ,sub_eq_iff_eq_add]
  rw [filter_congr eq]

omit [DecidableEq V] in
theorem known_both (hC : C.Nonempty) {a b : D}
    (hx : ∀ π ∈ C,L (π x) = a) (hy : ∀ π ∈ C,L (π y) = b) (η : D) :
    probability C L x y η = if a-b = η then 1 else 0 := by
  have eq (π : Equiv.Perm V) (hπ : π ∈ C) : L (π x) - L (π y) = η ↔ a-b = η := by
    rw [hx π hπ,hy π hπ]
  unfold probability
  rw [filter_congr eq]
  by_cases e : a-b = η
  · simp [e,(card_pos.mpr hC).ne']
  · simp [e]

end OASlots119
#print axioms OASlots119.history_remaining
#print axioms OASlots119.Remaining.count_one
#print axioms OASlots119.Remaining.count_pair
#print axioms OASlots119.Remaining.pair_prob
#print axioms OASlots119.Remaining.known_left
#print axioms OASlots119.Remaining.known_right
#print axioms OASlots119.known_both

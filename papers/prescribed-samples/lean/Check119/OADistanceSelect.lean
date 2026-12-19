import Check119.OADistanceCount
import Mathlib.Data.Rat.Cast.Order
open Finset
namespace OADistance119
variable {Ω E D : Type} [DecidableEq D] [Fintype D]
variable (obs : E → Ω → D) (w : Ω → ℕ)
def part (e : E) (s : Finset Ω) (d : D) := s.filter fun x => obs e x = d

def Minimum (e : E) (s : Finset Ω) (d : D) : Prop :=
  (part obs e s d).Nonempty ∧ ∀ c,
    (∑ x ∈ part obs e s d, w x) * (part obs e s c).card ≤
    (∑ x ∈ part obs e s c, w x) * (part obs e s d).card

theorem minimum_exists (e : E) (s : Finset Ω) (hs : s.Nonempty) :
    ∃ d, Minimum obs w e s d := by
  let t := univ.filter (fun d => (part obs e s d).Nonempty)
  obtain ⟨y,hy⟩ := hs
  have ht : t.Nonempty := ⟨obs e y,mem_filter.mpr ⟨mem_univ _,y,mem_filter.mpr ⟨hy,rfl⟩⟩⟩
  obtain ⟨d,hd,h⟩ := t.exists_min_image
    (fun c => ((∑ x ∈ part obs e s c, w x : ℕ) : ℚ) / (part obs e s c).card) ht
  have dpos := (mem_filter.mp hd).2
  refine ⟨d,dpos,fun c => ?_⟩
  rcases (part obs e s c).eq_empty_or_nonempty with h0|hc
  · simp [h0]
  have le := h c (mem_filter.mpr ⟨mem_univ _,hc⟩)
  have pd := card_pos.mpr dpos
  have pc := card_pos.mpr hc
  have hle := (div_le_div_iff₀ (by exact_mod_cast pd : (0:ℚ) < (part obs e s d).card)
      (by exact_mod_cast pc : (0:ℚ) < (part obs e s c).card)).mp le
  exact_mod_cast hle

theorem Minimum.strict {e : E} {s : Finset Ω} {d : D}
    (h : Minimum obs w e s d) (hs : (∑ x ∈ s, w x) < s.card) :
    (∑ x ∈ part obs e s d, w x) < (part obs e s d).card := by
  have hl := sum_le_sum (s := univ) fun c _ => h.2 c
  rw [← mul_sum,← sum_mul] at hl
  have eq : ∑ c, (part obs e s c).card = s.card := by
    simpa [part] using sum_fiberwise s (obs e) (fun _ => (1:ℕ))
  rw [eq] at hl
  unfold part at hl
  rw [sum_fiberwise] at hl
  have hl' := hl.trans_lt (Nat.mul_lt_mul_of_pos_right hs (card_pos.mpr h.1))
  rw [Nat.mul_comm s.card] at hl'
  exact Nat.lt_of_mul_lt_mul_right hl'

def Greedy : List E → Finset Ω → Finset Ω → Prop
  | [], s, t => t = s
  | e :: l, s, t => ∃ d, Minimum obs w e s d ∧ Greedy l (part obs e s d) t

theorem greedy_exists (l : List E) (s : Finset Ω) (hs : s.Nonempty) :
    ∃ t, Greedy obs w l s t := by
  induction l generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons e l ih =>
    obtain ⟨d,hd⟩ := minimum_exists obs w e s hs
    obtain ⟨t,ht⟩ := ih _ hd.1
    exact ⟨t,d,hd,ht⟩

omit [Fintype D] in
theorem Greedy.agree {l : List E} {s t : Finset Ω} (h : Greedy obs w l s t) :
    t ⊆ s ∧ ∀ x ∈ t, ∀ y ∈ t, ∀ e ∈ l, obs e x = obs e y := by
  induction l generalizing s with
  | nil =>
    change t = s at h
    simp [h]
  | cons e l ih =>
    obtain ⟨d,_,hh⟩ := h
    obtain ⟨sub,agree⟩ := ih hh
    refine ⟨sub.trans (filter_subset _ _),fun x hx y hy a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|h'
    · exact (mem_filter.mp (sub hx)).2.trans (mem_filter.mp (sub hy)).2.symm
    exact agree x hx y hy a h'

theorem Greedy.strict {l : List E} {s t : Finset Ω} (h : Greedy obs w l s t)
    (hs : (∑ x ∈ s, w x) < s.card) : (∑ x ∈ t, w x) < t.card := by
  induction l generalizing s with
  | nil =>
    change t = s at h
    exact h.symm ▸ hs
  | cons e l ih =>
    obtain ⟨d,hd,hh⟩ := h
    exact ih hh (Minimum.strict _ _ hd hs)

/-- Every choice of minimizers succeeds, even when several underlying permutations
agree on every exposed image. -/
theorem Greedy.zero {l : List E} {s t : Finset Ω} (h : Greedy obs w l s t)
    (hs : (∑ x ∈ s, w x) < s.card)
    (determines : ∀ x y, (∀ e ∈ l, obs e x = obs e y) → w x = w y) :
    t.Nonempty ∧ ∀ x ∈ t, w x = 0 := by
  have ht := Greedy.strict _ _ h hs
  refine ⟨card_pos.mp ((Nat.zero_le _).trans_lt ht),fun x hx => ?_⟩
  by_contra! hpos
  apply ht.not_ge
  have aux : ∑ _ ∈ t, (1:ℕ) ≤ ∑ y ∈ t, w y := by
    apply sum_le_sum
    intro y hy
    rw [← determines x y ((Greedy.agree _ _ h).2 x hx y hy)]
    omega
  simpa using aux

end OADistance119
#print axioms OADistance119.greedy_exists
#print axioms OADistance119.Greedy.zero

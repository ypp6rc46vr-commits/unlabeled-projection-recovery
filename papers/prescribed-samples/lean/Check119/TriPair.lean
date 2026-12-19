import Check119.TriPlane
namespace Tri119
open Finset
variable {I : Type} [DecidableEq I]
def freq (s : Finset I) (c : I → Hue) (a : Hue) := (s.filter fun i => c i = a).card

omit [DecidableEq I] in
theorem total (s : Finset I) (c : I → Hue) : freq s c 0 + freq s c 1 + freq s c 2 = s.card := by
  have h := card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=c) (by intro i _; exact mem_univ _)
  simpa [Fin.sum_univ_succ,freq,add_assoc] using h.symm

theorem remove {s : Finset I} {i : I} (hi : i ∈ s) (c : I → Hue) (a : Hue) :
    freq (s.erase i) c a + (if c i = a then 1 else 0) = freq s c a := by
  unfold freq
  rw [filter_erase]
  split
  · exact card_erase_add_one (mem_filter.mpr ⟨hi,by assumption⟩)
  rename_i h
  simp [erase_eq_of_notMem (show i ∉ s.filter (fun j => c j = a) by simp [h])]

omit [DecidableEq I] in
theorem pick {s : Finset I} {c : I → Hue} {a : Hue} (p : 0 < freq s c a) :
    ∃ i ∈ s, c i = a := by
  obtain ⟨i,h⟩ := card_pos.mp p
  exact ⟨i,mem_filter.mp h⟩

omit [DecidableEq I] in
theorem colors {s : Finset I} {c : I → Hue} {n : ℕ} (h : s.card = 2*(n+1))
    (cap : ∀ a, freq s c a ≤ n+1) :
    ∃ a b, a ≠ b ∧ 0 < freq s c a ∧ 0 < freq s c b ∧
      ∀ r, r ≠ a → r ≠ b → freq s c r ≤ n := by
  have p := total s c
  have u := cap 0
  have v := cap 1
  have w := cap 2
  by_cases l : freq s c 0 ≤ n ∧ 0 < freq s c 1 ∧ 0 < freq s c 2
  · exact ⟨1,2,by decide,l.2.1,l.2.2,by intro r;fin_cases r <;> simp +decide [l.1]⟩
  by_cases k : freq s c 1 ≤ n ∧ 0 < freq s c 0 ∧ 0 < freq s c 2
  · exact ⟨0,2,by decide,k.2.1,k.2.2,by intro r;fin_cases r <;> simp +decide [k.1]⟩
  exact ⟨0,1,by decide,by omega,by omega,by
    intro r;fin_cases r <;> simp +decide;omega⟩

def Paired {I : Type} (s : Finset I) (c : I → Hue) (n : ℕ) (f : I → ℕ) :=
  ∀ k < n, ∃ i ∈ s, ∃ j ∈ s, f i = k ∧ f j = k ∧ c i ≠ c j

theorem pairing (s : Finset I) (c : I → Hue) (n : ℕ) (h : s.card = 2*n)
    (cap : ∀ a, freq s c a ≤ n) : ∃ f, Paired s c n f := by
  induction n generalizing s with
  | zero => exact ⟨fun _ => 0, fun _ e => by omega⟩
  | succ n ih =>
    obtain ⟨a,b,ne,ha,hb,hc⟩ := colors h cap
    obtain ⟨i,hi,r⟩ := pick ha
    obtain ⟨j,hj,q⟩ := pick hb
    have ji : j ≠ i := by intro eq;subst j;exact ne (r.symm.trans q)
    have u := mem_erase.mpr ⟨ji,hj⟩
    have v := card_erase_add_one hi
    have w := card_erase_add_one u
    obtain ⟨f,hf⟩ := ih ((s.erase i).erase j) (by omega) (by
      intro t
      have x := remove hi c t
      have y := remove u c t
      rw [r] at x
      rw [q] at y
      by_cases ea : a=t
      · rw [if_pos ea] at x;have := cap t;omega
      by_cases eb : b=t
      · rw [if_pos eb] at y;have := cap t;omega
      have := hc t (Ne.symm ea) (Ne.symm eb)
      omega)
    refine ⟨fun x => if x=i ∨ x=j then n else f x,fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with u'|rfl
    · obtain ⟨x,hx,y,hy,ex,ey,t⟩ := hf k u'
      simp only [mem_erase] at hx hy
      exact ⟨x,hx.2.2,y,hy.2.2,by simp [hx.1,hx.2.1,ex],by simp [hy.1,hy.2.1,ey],t⟩
    exact ⟨i,hi,j,hj,by simp,by simp,by rwa [r,q]⟩
end Tri119
#print axioms Tri119.pairing

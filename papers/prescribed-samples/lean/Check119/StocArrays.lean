import Check119.StocJoin
import Check119.StocGrowthReal
import Check119.StocGrowthWork

namespace StocArrays119
open StocSize119 StocBlock119 StocGrowth119 Real

def Pass (m n t w : ℕ) :=
  512*height m t*t ≤ m ∧ (2*candidate m n t w^2)^(16*height m t^2) < n^m

theorem rows (m n t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n) :
    ∃ R : Fin (actual m n t) → Fin m → Fin n, OAAny119.Spec t R ∧
      (Pass m n t (build m n t).card → Close (height m t) R) := by
  let w := (build m n t).card
  obtain ⟨_,lo,_,_⟩ := verified m n t hn hm
  by_cases g : Pass m n t w
  · have hp : n ≤ pick m n t w := by
      have p : n ≤ n^t := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) ht
      unfold pick
      split
      · exact p.trans lo
      exact p.trans (initial_lower _ _ _ hn)
    obtain ⟨X,hu⟩ := base_list m n t ht hm hn
    obtain ⟨R,s,f⟩ := StocArrays119.join ht hn (le_max_left 4 _) hp g.1 g.2 X hu
    have e : actual m n t = candidate m n t w := if_pos g
    rw [e]
    exact ⟨R,s,fun _ => f⟩
  · have e : actual m n t = w := if_neg g
    rw [e]
    obtain ⟨R,s⟩ := fallback_rows m n t hn hm
    exact ⟨R,s,fun p => (g p).elim⟩

noncomputable def family (m n t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n) :=
  Classical.choose (rows m n t ht hm hn)

theorem theorem_one_math (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (m n t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n),
      let N := actual m n t
      let R := family m n t ht hm hn
      let r := (m:ℝ)/t
      let x := (n:ℝ)*r
      OAAny119.Spec t R ∧ n^t ≤ N ∧ (N:ℝ) ≤ ((C:ℝ)*n*m/t)^((2+ε)*t) ∧
      (2^32*t ≤ m → Close (height m t) R ∧
        log N ≤ 2*t*log x + 1100*t*log (log (4*x)) +
          16384*t*height m t*log (2*x)/r) := by
  obtain ⟨C,hc,u⟩ := uniform_eps ε he
  refine ⟨C,hc,?_⟩
  intro m n t ht hm hn N R r x
  obtain ⟨_,lo,hi,_⟩ := verified m n t hn hm
  have s := Classical.choose_spec (rows m n t ht hm hn)
  refine ⟨s.1,output_lower m n t _ hn lo,u m n t _ ht hm hn lo hi,?_⟩
  intro hr
  obtain ⟨len,g,_⟩ := gates m n t _ ht hn lo hi hr
  exact ⟨s.2 ⟨len,g⟩,asymptotic_bound m n t _ ht hn lo hi hr⟩

set_option exponentiation.threshold 30000000 in
theorem work_sizes :
    ∃ D : ℕ, ∀ m n t : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n →
      let w := (build m n t).card
      let N := actual m n t
      initial m n t ≤ N^1600 ∧ candidate m n t w ≤ N^30000000 ∧
      2^min m (2*L m n t*t) ≤ N^3200 ∧
      (used_fallback m n t w → fallback m n t ≤ N^D) := by
  obtain ⟨D,u⟩ := fallback_scale
  refine ⟨D,?_⟩
  intro m n t ht hm hn w N
  obtain ⟨_,lo,hi,_⟩ := verified m n t hn hm
  obtain ⟨a,b⟩ := all_scales m n t w ht hm hn lo hi
  exact ⟨a,b,lp_scale m n t w ht hm hn lo hi,u m n t w ht hm hn lo hi⟩
end StocArrays119
#print axioms StocArrays119.rows
#print axioms StocArrays119.theorem_one_math
#print axioms StocArrays119.work_sizes

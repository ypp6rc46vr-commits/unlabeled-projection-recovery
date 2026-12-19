import Check119.OAAny

open Finset OADistance119 OASize119 OAFallback119
namespace OAAny119

def Suitable (m t n q : ℕ) : Prop := q.Prime ∧ 16*m^2 < q*t^2 ∧ n ∣ q-1

/-- Numerical input from the prime progression bound. Integer upper rounding
is only used for the estimate, never to relax the strict lower test. -/
def PrimeBound (c : ℕ) : Prop := ∀ m t n : ℕ, 1 ≤ t → 256*t ≤ m → 2 ≤ n →
  ∃ q, Suitable m t n q ∧ q ≤ c*(n+16*(m/t+1)^2)^5

theorem least_prime {c m t n : ℕ} (hp : PrimeBound c) (ht : 1 ≤ t)
    (hm : 256*t ≤ m) (hn : 2 ≤ n) :
    ∃ q, IsLeast {q | Suitable m t n q} q ∧ q ≤ c*(n+16*(m/t+1)^2)^5 := by
  classical
  obtain ⟨q,hq,le⟩ := hp m t n ht hm hn
  have h : ∃ j, Suitable m t n j := ⟨q,hq⟩
  exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ hx => Nat.find_min' h hx⟩,(Nat.find_min' h hq).trans le⟩

def constant (c : ℕ) := max (34*c) (cost (threshold c))

def Target (A C m t n : ℕ) : Prop := ∃ s, 0 < s ∧ s*t^(33*t) ≤ (C*n*m)^(33*t) ∧
    ∃ r : Fin s → Fin m → Fin n, Spec t r ∧
    (A*t ≤ m → Far r ∧ ∀ J : Finset (Fin m), J.card ≤ t →
      Function.Injective (fun x => fun i : {i // i ∉ J} => r x i))

theorem fallback_target {m t n c : ℕ} (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (small : m < threshold c*t) : Target (threshold c) (constant c) m t n := by
  obtain ⟨s,pos,ub,r,hr⟩ := small_any m t n (threshold c) ht hm hn small.le
  refine ⟨s,pos,?_,r,hr,fun le => (small.not_ge le).elim⟩
  have co : 0 < cost (threshold c) := Nat.pow_pos (by omega)
  have upper := ub.trans (Nat.pow_le_pow_right (Nat.mul_pos co (show 0 < n by omega))
    (by omega : 2*t ≤ 33*t))
  refine (Nat.mul_le_mul_right _ upper).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_right _ _)) hm) _

theorem construct {c : ℕ} (hc : 1 ≤ c) (hp : PrimeBound c) (m t n : ℕ) (ht : 1 ≤ t)
    (hm : t ≤ m) (hn : 2 ≤ n) : Target (threshold c) (constant c) m t n := by
  by_cases large : 256*t ≤ m
  · obtain ⟨q,least,hq⟩ := least_prime hp ht large hn
    obtain ⟨pr,gt,d⟩ := show Suitable m t n q from least.1
    by_cases cut : (rowCount n q t)^32 < n^(7*m)
    · obtain ⟨r,hr,hf⟩ := main_any m t n q ht large hn pr gt d cut
      have pos : 0 < rowCount n q t := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos pr.pos)
      refine ⟨_,pos,?_,r,hr,fun _ => ⟨hf,fun J hJ => hf.puncture J ?_⟩⟩
      · exact (output_bound m t n q c ht hm hn hc hq).trans
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))) _)
      · rw [Fintype.card_fin]; omega
    exact fallback_target ht hm hn (lt_of_not_ge fun le =>
      cut (eventual_cut m t n q c ht hn hc hq le).2)
  exact fallback_target ht hm hn (lt_of_not_ge fun le =>
    large ((Nat.mul_le_mul_right t (show 256 ≤ threshold c by unfold threshold; omega)).trans le))

theorem all_parameters (h : ∃ c, 1 ≤ c ∧ PrimeBound c) :
    ∃ A C : ℕ, ∀ m t n : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n → Target A C m t n := by
  obtain ⟨c,hc,hp⟩ := h
  exact ⟨threshold c,constant c,construct hc hp⟩
end OAAny119

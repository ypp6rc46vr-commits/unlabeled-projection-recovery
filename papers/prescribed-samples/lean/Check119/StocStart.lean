import Check119.StocBalanced
import Check119.StocCycle
import Check119.StocShiftRun
import Check119.StocBlockSelect

namespace StocArrays119
open StocInput119 StocSize119 StocBlock119 Finset

theorem start (m n t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n) :
    ∃ Y : Fin (initial m n t) → Fin m → Fin n, Strength t Y := by
  let q := 2^L m n t
  have hq : 4*n ≤ q := by
    refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < 2) (up (64*n*m) t))
    apply Nat.le_of_mul_le_mul_right _ ht
    exact le_trans (by nlinarith [Nat.mul_le_mul_left n hm] : 4*n*t ≤ 64*n*m)
      (up_bounds _ _ ht).1
  suffices ∃ c : Channel (ZMod q) n, Balanced c ∧
      (univ.filter fun i => c.a i ≠ c.b i).card ≤ 4*n by
    obtain ⟨c,b,u⟩ := this
    exact StocShift119.selected_list m n t ht hm hn c b u
  by_cases e : n = 2
  · subst n
    have ev : 2 ∣ q := by
      apply dvd_pow_self
      intro he
      simp [q,he] at hq
    refine StocBalanced119.realize (n:=2) (q:=q) (by decide) (Equiv.refl _)
      (fun _ _ => 1) (fun _ => q/2-4) (by intros; norm_num) ?_ _ (ZMod.card q)
    intro i
    simp
    omega
  obtain ⟨e,a,z,b,f⟩ := StocCycle119.cycle n q (by omega) hq
  exact StocBalanced119.realize (by omega) e a z b f _ (ZMod.card q)

theorem fallback_rows (m n t : ℕ) (hn : 2 ≤ n) (hm : t ≤ m) :
    ∃ X : Fin (build m n t).card → Fin m → Fin n, OAAny119.Spec t X := by
  obtain ⟨_,_,_,h⟩ := verified m n t hn hm
  obtain ⟨r,g,_⟩ := OAAny119.change_labels (t:=t) (fun z : ↥(build m n t) => z.val)
    (Fintype.card_coe _) (alphabet hn) Subtype.val_injective (by rw [alphabet hn]; exact h)
  exact ⟨r,g⟩

theorem base_list (m n t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n) :
    ∃ X : Fin (pick m n t (build m n t).card) → Fin m → Fin n, Strength t X := by
  unfold pick
  by_cases g : m ≤ n*t ∧ fallback m n t ≤ initial m n t
  · rw [if_pos g]
    obtain ⟨r,g⟩ := fallback_rows m n t hn hm
    exact ⟨r,by simpa only [Strength,Fintype.card_fin] using g.2⟩
  rw [if_neg g]
  exact start m n t ht hm hn

end StocArrays119
#print axioms StocArrays119.start
#print axioms StocArrays119.fallback_rows
#print axioms StocArrays119.base_list

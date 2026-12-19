import Check119.StocArrays

namespace StocPuncture119
open Finset StocTilt119 StocArrays119
variable {m n N h : ℕ}

/-- Project away k specified coordinates. -/
theorem project_injective {Y : Fin N → Fin m → Fin n}
    (hn : 2 ≤ n) (hh : 4 ≤ h) (hm : 0 < m) (close : Close h Y)
    (U : Finset (Fin m)) (small : 4*U.card ≤ m) :
    Function.Injective (fun i : Fin N => fun j : ↥(Uᶜ) => Y i j.val) := by
  intro i j eq
  by_contra ne
  have l : mismatches (Y i) (Y j) ≤ U.card := by
    apply card_le_card
    intro a ha
    by_contra aout
    exact (mem_filter.mp ha).2 (congrFun eq ⟨a,mem_compl.mpr aout⟩)
  have k : (mismatches (Y i) (Y j) : ℝ) / m ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_comm,one_mul]
    exact_mod_cast (Nat.mul_le_mul_left 4 l).trans small
  have g := (abs_lt.mp (close i j ne)).1
  rw [Fintype.card_fin] at g
  have a : 1/(n:ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have b : 1/(h:ℝ) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh)
  linarith

theorem singleton_bound {Y : Fin N → Fin m → Fin n}
    (hn : 2 ≤ n) (hh : 4 ≤ h) (hm : 0 < m) (close : Close h Y) :
    N ≤ n^(m-m/4) := by
  obtain ⟨U,_,e⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin m)))
    (n:=m/4) (by simp; omega)
  have a := Fintype.card_le_of_injective _ (project_injective hn hh hm close U (by omega))
  simpa [Fintype.card_fun,Finset.card_compl,e] using a

theorem half_excluded (m h : ℕ) (hm : 8 ≤ m) (hh : 4 ≤ h)
    (Y : Fin (2^(m-1)) → Fin m → Fin 2) : ¬Close h Y := by
  intro c
  have l := singleton_bound (by decide : 2 ≤ 2) hh (by omega) c
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m-m/4 < m-1)).not_ge l
end StocPuncture119
#print axioms StocPuncture119.project_injective
#print axioms StocPuncture119.singleton_bound
#print axioms StocPuncture119.half_excluded

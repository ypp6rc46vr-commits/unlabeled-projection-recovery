import Check119.StocExposeFast
import Mathlib.Data.Nat.Size
namespace StocExpose119
open Finset

theorem bits_pow {q k x : ℕ} (h : x ≤ q^k) :
    x.size ≤ k*q.size+1 := by
  have le := Nat.pow_le_pow_left (Nat.lt_size_self q).le k
  rw [← pow_mul,Nat.mul_comm q.size] at le
  exact (Nat.size_le_size (h.trans le)).trans_eq Nat.size_pow

def operands (n u k : ℕ) : List ℕ :=
  let den := k.factorial * (u-k).factorial
  let coeff := u.factorial / den
  let z := (n-1)^(u-k)
  [u.factorial,k.factorial,(u-k).factorial,den,coeff,z,coeff*z]

theorem operand_size (n m u k : ℕ) (le : u ≤ m) (lk : k ≤ u)
    (x : ℕ) (hx : x ∈ operands n u k) :
    x.size ≤ (2*m)*(m+n+1).size+1 := by
  let a := m+n+1
  have ha : 0 < a := Nat.succ_pos _
  have fac (c : ℕ) (h : c ≤ u) : c.factorial ≤ a^c :=
    (Nat.factorial_le_pow c).trans (Nat.pow_le_pow_left (by unfold a; omega) _)
  have mul : k.factorial * (u-k).factorial ≤ a^m := by
    refine (Nat.mul_le_mul (fac k lk) (fac (u-k) (by omega))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right ha (by omega)
  have one (c : ℕ) (h : c ≤ u) := (fac c h).trans (Nat.pow_le_pow_right ha (by omega : c ≤ m))
  have div : u.factorial / (k.factorial * (u-k).factorial) ≤ a^m :=
    (Nat.div_le_self _ _).trans (one u le_rfl)
  have pw : (n-1)^(u-k) ≤ a^m :=
    (Nat.pow_le_pow_left (by unfold a; omega : n-1 ≤ a) _).trans
      (Nat.pow_le_pow_right ha (by omega))
  have big := Nat.pow_le_pow_right ha (by omega : m ≤ 2*m)
  apply bits_pow
  simp only [operands,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one u le_rfl).trans big
  · exact (one k lk).trans big
  · exact (one _ (Nat.sub_le u k)).trans big
  · exact mul.trans big
  · exact div.trans big
  · exact pw.trans big
  · rw [two_mul,pow_add]
    exact Nat.mul_le_mul div pw

theorem partial_size (n m u c : ℕ) (r : ℕ → Bool) (hn : 0 < n) (le : u ≤ m)
    (s : Finset ℕ) (hs : s ⊆ range (u+1)) :
    (∑ k ∈ s, term n r u c k).size ≤ m*n.size+1 := by
  apply bits_pow
  exact (sum_le_sum_of_subset hs).trans ((tail_le n r hn u c).trans (Nat.pow_le_pow_right hn le))

variable {m : ℕ} {ι Q D : Type} [Fintype ι] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]

theorem score_le (a b : Fin m → D) (u v : Fin m → Q) (r : ℕ → Bool) (s : State m Q D) :
    score a b u v r s ≤ Fintype.card D ^ m := by
  rw [score,direct_eq]
  apply price_le _ _ Fintype.card_pos
  apply (sum_le_card_nsmul _ _ (1:ℕ) (fun _ _ => by unfold free; split <;> omega)).trans
  simp

theorem objective_size (a b : ι → Fin m → D) (u v : ι → Fin m → Q)
    (r : ι → ℕ → Bool) (s : State m Q D) (E : Finset ι) :
    (∑ i ∈ E, score (a i) (b i) (u i) (v i) (r i) s).size ≤
      (Fintype.card ι).size + m*(Fintype.card D).size + 1 := by
  have h := sum_le_card_nsmul E _ (Fintype.card D^m)
    (fun i _ => score_le (a i) (b i) (u i) (v i) (r i) s)
  rw [smul_eq_mul] at h
  have e := (card_le_univ E).trans (Nat.lt_size_self _).le
  have p := Nat.pow_le_pow_left (Nat.lt_size_self (Fintype.card D)).le m
  rw [← pow_mul,mul_comm _ m] at p
  have le := h.trans (Nat.mul_le_mul e p)
  rw [← pow_add] at le
  exact (Nat.size_le_size le).trans_eq Nat.size_pow

end StocExpose119
#print axioms StocExpose119.operand_size
#print axioms StocExpose119.partial_size
#print axioms StocExpose119.score_le
#print axioms StocExpose119.objective_size

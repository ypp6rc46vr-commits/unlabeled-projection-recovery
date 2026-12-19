import Check119.OAConstruction

open Finset OADistance119
namespace OACost119

theorem lower (t n q : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (hq : 1 ≤ q) :
    n ≤ rowCount n q t ∧ q ≤ rowCount n q t ∧
    n^(18*t) ≤ rowCount n q t ∧ q^(3*t) ≤ rowCount n q t := by
  have b : 0 < n := by omega
  have a : n^(18*t) ≤ rowCount n q t := Nat.le_mul_of_pos_right _ (Nat.pow_pos hq)
  have d : q^(3*t) ≤ rowCount n q t := Nat.le_mul_of_pos_left _ (Nat.pow_pos b)
  refine ⟨?_,?_,a,d⟩
  · exact le_trans (by simpa using Nat.pow_le_pow_right b (by omega : 1 ≤ 18*t)) a
  · exact le_trans (by simpa using Nat.pow_le_pow_right hq (by omega : 1 ≤ 3*t)) d

theorem drop_weights (a b x y z : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : a*x + b*y < z) : a + b < z :=
  lt_of_le_of_lt (Nat.add_le_add (Nat.le_mul_of_pos_right _ hx) (Nat.le_mul_of_pos_right _ hy)) h

theorem main_counts (m t n q v : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (hq : 16*m^2 < q*t^2) (hv : 2 ≤ v) (le : v ≤ n) :
    let s := rowCount n q t
    q^(4*t) ≤ s^2 ∧ m.choose t + m.choose (8*t) < s^2 ∧
    v^(18*t) ≤ s ∧ (128*t).choose t + (128*t).choose (112*t) < s^6 ∧
    m*(q-1)*n ≤ m*s^2 := by
  intro s
  have qp : 0 < q := Nat.pos_of_ne_zero (by intro e; simp [e] at hq)
  have vp : 0 < v := by omega
  obtain ⟨ns,qs,nb,qb⟩ := lower t n q ht hn qp
  have out : q^(6*t) ≤ s^2 := by
    rw [show 6*t=3*t*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left qb _
  have seed := (Nat.pow_le_pow_left le _).trans nb
  refine ⟨(Nat.pow_le_pow_right qp (by omega : 4*t ≤ 6*t)).trans out,
    (drop_weights _ _ _ _ _ (Nat.pow_pos qp) (Nat.pow_pos qp) (outer_test m t q ht hm hq)).trans_le out,
    seed,?_,?_⟩
  · refine (drop_weights _ _ _ _ _ (Nat.pow_pos vp) (Nat.pow_pos vp) (seed_test t v ht hv)).trans_le ?_
    refine (Nat.pow_le_pow_right vp (by omega : 103*t ≤ 18*t*6)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left seed _
  rw [mul_assoc,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.sub_le q 1).trans qs) ns)

theorem rank_den (v cells s d : ℕ) (hv : v ≤ s) (pos : 0 < v) (h : d ∣ v^cells) :
    d ≤ 2^(s*cells) := by
  rw [pow_mul]
  exact (Nat.le_of_dvd (Nat.pow_pos pos) h).trans
    (Nat.pow_le_pow_left (hv.trans Nat.lt_two_pow_self.le) _)

theorem maps_den {I : Type} [Fintype I] (a : I → ℕ) (s d : ℕ)
    (ha : ∀ i, a i ≤ s) (hd : d ∣ ∏ i, (a i).factorial) :
    d ≤ 2^(s*s*Fintype.card I) := by
  refine (Nat.le_of_dvd (prod_pos (fun _ _ => Nat.factorial_pos _)) hd).trans ?_
  have b (i : I) : (a i).factorial ≤ 2^(s*s) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left
      ((ha i).trans Nat.lt_two_pow_self.le) _).trans (Nat.pow_le_pow_right (by positivity) (ha i)))
  rw [pow_mul (2:ℕ) (s*s),← card_univ,← prod_const]
  exact prod_le_prod' (fun i _ => b i)

theorem witness_bits (s m w : ℕ) (h : w ≤ s^2 * 2^m) : w ≤ 2^(s*2+m) := by
  rw [pow_add,pow_mul]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

end OACost119

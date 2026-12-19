import Check119.StocJointFinish
namespace JointUnion119
open StocTilt119 Finset StocSize119
variable {m n h N : ℕ} {X : Fin N → Fin m → Fin n}

theorem necessary (hn : 2 ≤ n) (hh : 4 ≤ h) (hm : 0 < m)
    (ok : StocArrays119.Close h X) (A : Finset (Fin m))
    (large : m*(n+h) ≤ A.card*n*h) :
    Function.Injective (fun i : Fin N => fun j : ↥A => X i j.val) := by
  intro i j he
  by_contra ne
  let S := (univ.filter fun k => X i k = X j k)
  have le : A.card ≤ S.card := card_le_card (fun k hk =>
    mem_filter.mpr ⟨mem_univ _,congrFun he ⟨k,hk⟩⟩)
  have hd : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  apply (not_le_of_gt ((near_iff hm _ _).mp (ok i j ne)))
  apply (rejected hd hh _ _).mp
  rw [Fintype.card_fin,reject,decide_eq_true_eq]
  apply Or.inl
  rw [← Nat.mul_add]
  exact large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))

theorem upper (hn : 2 ≤ n) (hh : 4 ≤ h) (hm : 0 < m)
    (ok : StocArrays119.Close h X) :
    N ≤ n^(up (m*(n+h)) (n*h)) := by
  let u := up (m*(n+h)) (n*h)
  by_cases e : u ≤ m
  · obtain ⟨A,_,s⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin m)))
      (n:=u) (by simpa using e)
    have d : m*(n+h) ≤ A.card*n*h := by
      rw [s,Nat.mul_assoc]
      exact (up_bounds _ _ (by positivity : 0 < n*h)).1
    have a := Fintype.card_le_of_injective _ (necessary hn hh hm ok A d)
    simpa [Fintype.card_fun,s,u] using a
  have hd : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have a := Fintype.card_le_of_injective _ (simple hd hh ok)
  have v : N ≤ n^m := by simpa [Fintype.card_fun] using a
  exact v.trans (Nat.pow_le_pow_right (by omega : 0 < n) (le_of_not_ge e))

theorem rank_count (p v B t : ℕ) (hp : 2 ≤ p) :
    let d := t*v + Nat.clog p (4*B.choose t)
    4*B.choose t*p^(t*v) ≤ p^d := by
  intro d
  unfold d
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog hp _)

theorem dimensions {a b L k : ℕ} (hl : 1 ≤ L)
    (g : L*(a+b)+a*b ≤ k) :
    a+b ≤ k ∧ a*b ≤ k :=
  ⟨((Nat.le_mul_of_pos_left _ hl).trans (Nat.le_add_right _ _)).trans g,
    (Nat.le_add_left _ _).trans g⟩
end JointUnion119
#print axioms JointUnion119.necessary
#print axioms JointUnion119.upper
#print axioms JointUnion119.rank_count
#print axioms JointUnion119.dimensions

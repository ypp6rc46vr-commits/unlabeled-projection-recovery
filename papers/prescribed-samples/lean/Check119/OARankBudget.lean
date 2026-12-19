import Check119.OARankStep
import Check119.OARandomBound
import Check119.OADistanceBinomial

namespace OARankStep119
open Finset Matrix Module OARandom119

variable {H U : Type} [Fintype H] [DecidableEq H] [Fintype U] [DecidableEq U]
  (Q : Type) [Field Q] [Fintype Q] {n : ℕ}

abbrev Width {n : ℕ} (test : Fin n → Bool) := Fintype.card {i // test i = true}

/-- The dynamic program with zero initial space counts precisely the
ambient matrices missing the requested rank on the designated rectangle. -/
theorem future_bad (α : U ↪ H) (r : ℕ) (test : Fin n → Bool) :
    future (Fintype.card Q) (Fintype.card H) (Fintype.card U)
      (miss r) n test (finrank Q (⊥ : Space U Q)) =
    bad (fun M : Matrix H (Fin n) Q =>
      (M.submatrix α (fun i : {i // test i = true} => i.val)).rank ≠ r) := by
  classical
  let e : (Fin n → H → Q) ≃ Matrix H (Fin n) Q :=
    ⟨fun x => Matrix.of fun j i => x i j,fun M i j => M j i,fun _ => rfl,fun _ => rfl⟩
  rw [← exact_recurrence α]
  unfold bad
  rw [← Nat.cast_id (Finset.card _),← sum_boole]
  apply Fintype.sum_equiv e
  intro x
  rw [← finish_matrix α n test x]
  unfold miss
  split_ifs with h hx hy
  · contradiction
  · rfl
  · rfl
  · exact (hy h).elim

theorem fine (α : U ↪ H) (r d : ℕ) (test : Fin n → Bool)
    (gap : (r = Width test ∧ Fintype.card U = Width test + d) ∨
      (r = Fintype.card U ∧ Width test = Fintype.card U + d)) :
    Fintype.card Q ^ d * future (Fintype.card Q) (Fintype.card H) (Fintype.card U)
      (miss r) n test (finrank Q (⊥ : Space U Q)) ≤ Fintype.card (H → Q) ^ n := by
  rw [future_bad Q α]
  have e : Fintype.card (Matrix H (Fin n) Q) = Fintype.card (H → Q)^n := by
    simp [Matrix,← pow_mul,mul_comm]
  rw [← e]
  rcases gap with ⟨rfl,g⟩|⟨rfl,g⟩
  · exact bad_columns_gap Q α _ α.injective Subtype.val_injective d g
  · exact bad_rows_gap Q α _ α.injective Subtype.val_injective d g

variable {A B : Type} [Fintype A] [Fintype B] {E : A ⊕ B → Type}
    [∀ j,Fintype (E j)] [∀ j,DecidableEq (E j)]
    (α : ∀ j, E j ↪ H) (target : A ⊕ B → ℕ) (test : A ⊕ B → Fin n → Bool)

include α in
theorem initial (d e : ℕ)
    (left : ∀ a, target (.inl a) = Width (test (.inl a)) ∧
      Fintype.card (E (.inl a)) = Width (test (.inl a)) + d)
    (right : ∀ b, target (.inr b) = Fintype.card (E (.inr b)) ∧
      Width (test (.inr b)) = Fintype.card (E (.inr b)) + e)
    (budget : Fintype.card A * Fintype.card Q ^ e + Fintype.card B * Fintype.card Q ^ d <
      Fintype.card Q ^ (d+e)) :
    potential (Q := Q) (H := H) target (fun j => (⊥ : Space (E j) Q)) test <
      Fintype.card (H → Q) ^ n := by
  let q := Fintype.card Q
  let N := Fintype.card (H → Q) ^ n
  let w (j : A ⊕ B) := future q (Fintype.card H) (Fintype.card (E j))
      (miss (target j)) n (test j) (finrank Q (⊥ : Space (E j) Q))
  have l : q^d * ∑ a, w (.inl a) ≤ Fintype.card A * N := by
    rw [mul_sum]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun a _ => fine Q (α (.inl a)) _ d _ (.inl (left a)))
  have r : q^e * ∑ b, w (.inr b) ≤ Fintype.card B * N := by
    rw [mul_sum]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun b _ => fine Q (α (.inr b)) _ e _ (.inr (right b)))
  change ∑ j, w j < N
  rw [Fintype.sum_sum_type]
  apply Nat.lt_of_mul_lt_mul_left (a := q^(d+e))
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right budget (show 0 < N from Nat.pow_pos Fintype.card_pos))
  rw [pow_add,add_mul,mul_add]
  convert Nat.add_le_add (Nat.mul_le_mul_left (q^e) l) (Nat.mul_le_mul_left (q^d) r) using 1 <;>
    simp only [q,mul_assoc,mul_left_comm]


def Success : Prop :=
    ∃ x : Fin n → H → Q,
      Greedy n (failures α target (fun _ => ⊥) test) x ∧
      ∀ j, (Matrix.of (fun (e : E j) (i : {i // test j i = true}) =>
        x i.val (α j e))).rank = target j

theorem outer_greedy (t : ℕ) (ht : 1 ≤ t) (hm : t ≤ n)
    (hq : 16*n^2 < Fintype.card Q*t^2)
    (ca : Fintype.card A = n.choose t) (cb : Fintype.card B = n.choose (8*t))
    (left : ∀ a, target (.inl a) = t ∧
      Fintype.card (E (.inl a)) = 3*t ∧ Width (test (.inl a)) = t)
    (right : ∀ b, target (.inr b) = 4*t ∧
      Fintype.card (E (.inr b)) = 4*t ∧ Width (test (.inr b)) = 8*t) :
    Success Q α target test := by
  apply greedy_matrix
  refine initial Q α target test (2*t) (4*t) ?_ ?_ ?_
  · intro a
    rw [(left a).1,(left a).2.1,(left a).2.2]
    omega
  · intro b
    rw [(right b).1,(right b).2.1,(right b).2.2]
    omega
  rw [ca,cb,show 2*t+4*t=6*t by omega]
  exact OADistance119.outer_test _ _ _ ht hm hq

theorem seed_greedy (t : ℕ) (ht : 1 ≤ t) (hv : 2 ≤ Fintype.card Q)
    (ca : Fintype.card A = (128*t).choose t)
    (cb : Fintype.card B = (128*t).choose (112*t))
    (left : ∀ a, target (.inl a) = 9*t ∧
      Fintype.card (E (.inl a)) = 18*t ∧ Width (test (.inl a)) = 9*t)
    (right : ∀ b, target (.inr b) = 18*t ∧
      Fintype.card (E (.inr b)) = 18*t ∧ Width (test (.inr b)) = 112*t) :
    Success Q α target test := by
  apply greedy_matrix
  refine initial Q α target test (9*t) (94*t) ?_ ?_ ?_
  · intro a
    rw [(left a).1,(left a).2.1,(left a).2.2]
    omega
  · intro b
    rw [(right b).1,(right b).2.1,(right b).2.2]
    omega
  rw [ca,cb,show 9*t+94*t=103*t by omega]
  exact OADistance119.seed_test _ _ ht hv

end OARankStep119
#print axioms OARankStep119.future_bad
#print axioms OARankStep119.fine
#print axioms OARankStep119.initial
#print axioms OARankStep119.outer_greedy
#print axioms OARankStep119.seed_greedy

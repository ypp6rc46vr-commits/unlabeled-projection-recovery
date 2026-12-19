import Check119.OARandomBound
import Check119.OAUniformSeed
open Finset Matrix Function OAUniform119
namespace OARandom119
variable {I H E G B R : Type} [Fintype I] [Fintype H] [Fintype E]
    [Fintype G] [Fintype B] [Fintype R] (Q : Type) [Field Q] [Fintype Q]

theorem outer_exists (α : E ↪ H) (t : ℕ) (he : Fintype.card E = 3*t)
    (hh : Fintype.card H = 4*t)
    (h : (Fintype.card I).choose t * Fintype.card Q ^ (4*t) +
         (Fintype.card I).choose (8*t) * Fintype.card Q ^ (2*t) < Fintype.card Q ^ (6*t)) :
    ∃ M : Matrix H I Q,
      (∀ T : Finset I, T.card = t →
        ((M.submatrix α id).submatrix id ((↑) : ↥T → I)).rank = T.card) ∧
      (∀ T : Finset I, T.card = 8*t →
        (M.submatrix id ((↑) : ↥T → I)).rank = Fintype.card H) := by
  classical
  refine avoid_subsets (I := I) (X := Matrix H I Q) t (8*t) (Fintype.card Q ^ (2*t)) (Fintype.card Q ^ (4*t))
    (fun (M : Matrix H I Q) T =>
      ((M.submatrix α id).submatrix id ((↑) : ↥T → I)).rank = T.card)
    (fun M T => (M.submatrix id ((↑) : ↥T → I)).rank = Fintype.card H) ?_ ?_ ?_
  · intro T hT
    have le := bad_columns_gap Q α ((↑) : ↥T → I) α.injective Subtype.val_injective
      (2*t) (by rw [Fintype.card_coe]; omega)
    rw [Fintype.card_coe] at le
    exact le
  · intro T hT
    exact bad_rows_gap Q id ((↑) : ↥T → I) injective_id Subtype.val_injective
      (4*t) (by rw [Fintype.card_coe]; omega)
  · rw [← pow_add,show 2*t+4*t = 6*t by omega]
    exact h

omit [Fintype B] [Fintype R] in
theorem joint_inj (T : Finset B) : Injective (joint (R := R) T) := by
  intro x y
  cases x <;> cases y <;> simp [joint]
  exact Subtype.ext

theorem seed_exists (t : ℕ) (hg : Fintype.card G = 18*t)
    (hb : Fintype.card B = 128*t) (hr : Fintype.card R = 8*t)
    (h : (128*t).choose t * Fintype.card Q ^ (94*t) +
         (128*t).choose (112*t) * Fintype.card Q ^ (9*t) < Fintype.card Q ^ (103*t)) :
    ∃ A : Matrix G (B ⊕ R) Q,
      (∀ T : Finset B, T.card = t →
        (A.submatrix id (joint T)).rank = t + Fintype.card R) ∧
      (∀ T : Finset B, T.card = 112*t →
        (A.submatrix id (fun i : ↥T => Sum.inl i.val)).rank = Fintype.card G) := by
  classical
  refine avoid_subsets (I := B) (X := Matrix G (B ⊕ R) Q) t (112*t) (Fintype.card Q ^ (9*t)) (Fintype.card Q ^ (94*t))
    (fun (A : Matrix G (B ⊕ R) Q) T => (A.submatrix id (joint T)).rank = t + Fintype.card R)
    (fun A T => (A.submatrix id (fun i : ↥T => Sum.inl i.val)).rank = Fintype.card G) ?_ ?_ ?_
  · intro T hT
    have le := bad_columns_gap Q (id : G → G) (joint (R := R) T) injective_id (joint_inj T)
      (9*t) (by rw [Fintype.card_sum,Fintype.card_coe]; omega)
    rw [Fintype.card_sum,Fintype.card_coe,hT] at le
    exact le
  · intro T hT
    exact bad_rows_gap Q id (fun i : ↥T => (Sum.inl i.val : B ⊕ R)) injective_id
      (fun _ _ eq => Subtype.ext (Sum.inl.inj eq)) (94*t) (by rw [Fintype.card_coe]; omega)
  · rw [hb,← pow_add,show 9*t + 94*t = 103*t by omega]
    exact h

end OARandom119
#print axioms OARandom119.outer_exists
#print axioms OARandom119.joint_inj
#print axioms OARandom119.seed_exists

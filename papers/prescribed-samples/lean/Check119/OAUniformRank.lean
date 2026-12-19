import Check119.OAUniformCount
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset Function Matrix
namespace OAUniform119
section Outer
variable {H I Q : Type} [Fintype H] [Field Q]

/-- Encode the row of coefficients u by multiplication on the left. -/
def encode (A : Matrix H I Q) (u : H → Q) := Aᵀ.mulVec u

theorem encode_add (A : Matrix H I Q) (u v : H → Q) :
    encode A (u + v) = encode A u + encode A v :=
  Matrix.mulVec_add _ _ _

theorem encode_surj [Fintype I] (A : Matrix H I Q) (h : A.rank = Fintype.card I) :
    Surjective (encode A) := by
  change Surjective Aᵀ.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact A.rank_transpose.trans h

theorem encode_inj [Fintype I] (A : Matrix H I Q) (h : A.rank = Fintype.card H) :
    Injective (encode A) := by
  change Injective Aᵀ.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have e := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, show Module.finrank Q (LinearMap.range Aᵀ.mulVecLin) =
    Fintype.card H from A.rank_transpose.trans h] at e
  exact Nat.add_left_cancel (e.trans (Nat.add_zero _).symm)

/-- The common full-column-rank condition acts on any chosen column set. -/
theorem uniform_of_rank [DecidableEq I] [Fintype Q] [DecidableEq Q] [DecidableEq H]
    (A : Matrix H I Q) (T : Finset I) (h : (A.submatrix id ((↑) : ↥T → I)).rank = T.card) :
    UniformOn T (encode A) := by
  let M := A.submatrix id ((↑) : ↥T → I)
  intro a b
  obtain ⟨v,hv⟩ := encode_surj M (h.trans (Fintype.card_coe _).symm) (b-a)
  apply card_equiv (Equiv.addRight v)
  intro u
  simp only [mem_filter,mem_univ,true_and]
  change encode M u = a ↔ encode M (u+v) = b
  rw [encode_add,hv]
  constructor
  · rintro e
    rw [e,add_sub_cancel]
  · intro e
    exact add_right_cancel (e.trans (add_sub_cancel a b).symm)

/-- Full row rank on any k columns bounds the agreement of any two messages. -/
theorem agree_lt [Fintype I] [DecidableEq I] [DecidableEq Q] (A : Matrix H I Q)
    (k : ℕ) (h : ∀ T : Finset I, T.card = k →
      (A.submatrix id ((↑) : ↥T → I)).rank = Fintype.card H)
    (u v : H → Q) (huv : u ≠ v) :
    (univ.filter fun i => encode A u i = encode A v i).card < k := by
  by_contra! le
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq le
  apply huv
  apply encode_inj _ (h T ht)
  funext i
  exact (mem_filter.mp (hT i.property)).2
end Outer
end OAUniform119

#print axioms OAUniform119.encode_surj
#print axioms OAUniform119.encode_inj
#print axioms OAUniform119.uniform_of_rank
#print axioms OAUniform119.agree_lt

namespace OAUniform119
variable {E H I Q : Type} [Fintype E] [Fintype H] [Field Q]

theorem encode_extend (A : Matrix H I Q) (α : E ↪ H) (u : E → Q) :
    encode A (extend α u 0) = encode (A.submatrix α id) u := by
  classical
  funext i
  change (∑ j, A j i * extend α u 0 j) = ∑ j, A (α j) i * u j
  rw [← sum_subset (subset_univ (univ.image α)) (by
    intro j _ hj
    have h : ¬∃ e, α e = j := by simpa using hj
    rw [extend_apply' _ _ _ h,Pi.zero_apply,mul_zero]),sum_image α.injective.injOn]
  simp only [α.injective.extend_apply]

theorem outer_sep [Fintype I] [DecidableEq I] [DecidableEq Q]
    (A : Matrix H I Q) (α : E ↪ H) (last : H) (hlast : last ∉ Set.range α)
    (k : ℕ) (h : ∀ T : Finset I, T.card = k →
      (A.submatrix id ((↑) : ↥T → I)).rank = Fintype.card H) :
    (∀ u, (univ.filter (fun i => encode (A.submatrix α id) u i = A last i)).card < k) ∧
    ∀ u v, u ≠ v → (univ.filter (fun i =>
      encode (A.submatrix α id) u i = encode (A.submatrix α id) v i)).card < k := by
  classical
  have elast : encode A (Pi.single last 1) = A last := by
    funext i
    change (∑ j, A j i * Pi.single (M := fun _ => Q) last 1 j) = _
    simp [Pi.single_apply]
  constructor
  · intro u
    have hn : extend α u 0 ≠ Pi.single last (1:Q) := by
      intro e
      have ev := congrFun e last
      rw [extend_apply' _ _ _ hlast,Pi.zero_apply,Pi.single_eq_same] at ev
      exact zero_ne_one ev
    simpa only [elast,encode_extend] using agree_lt A k h _ _ hn
  · intro u v huv
    have hn : extend α u 0 ≠ extend α v 0 := by
      intro e
      apply huv
      funext j
      simpa only [α.injective.extend_apply] using congrFun e (α j)
    simpa only [encode_extend] using agree_lt A k h _ _ hn
end OAUniform119
#print axioms OAUniform119.encode_extend
#print axioms OAUniform119.outer_sep

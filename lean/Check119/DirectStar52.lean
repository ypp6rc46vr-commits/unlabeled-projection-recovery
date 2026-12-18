import Check119.DirectStar52Minor
import Check119.DirectStar52Rows
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
namespace DirectStar52
open Finset Matrix MvPolynomial
noncomputable section
open scoped Classical
variable {I Z : Type} {d : ℕ}

variable {q : ℕ} [NeZero q]

theorem build (hq : 2 ≤ q) (tag : Vert q ↪ Fin d)
    (v : Rows q d × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    ∃ w : Vert q → Fin d → ℝ, LinearIndependent ℝ w ∧
      (∀ z,(∑ k,w z k * v (none,k))=1) ∧
      (∀ z,(∑ k,w z k * v (some (crossing z,none),k))=0) ∧
      (∀ z j,(∑ k,w z k * v (some (slot z,some j),k))=0) := by
  let D := design tag hq
  let w := normalized D v
  have step (z : Vert q) (i : Fin d) :
      (∑ k,w z k*v (row tag z i,k)) = if i=tag z then 1 else 0 :=
    value D v alg z i
  refine ⟨w,independent D v alg,?_,?_,?_⟩
  · intro z
    simpa only [center,if_pos rfl] using step z (tag z)
  · intro z
    have n := tag.injective.ne (mate_ne z).symm
    simpa only [outer,if_neg n] using step z (tag (mate z))
  intro z j
  obtain ⟨i,n,h⟩ := parallel tag z j
  simpa only [h,if_neg n] using step z i

theorem actual (hq : 2 ≤ q) (hd : 2*q≤d)
    (v : Rows q d × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    ∃ w : Fin q ⊕ Fin q → Fin d → ℝ, LinearIndependent ℝ w ∧
      (∀ z,(∑ k,w z k*v (none,k))=1) ∧
      ∀ (i : Fin q) (j : Option (Fin (d-2))),
        (∑ k,w (.inl i) k*v (some (i,j),k))=0 ∧
        (∑ k,w (.inr (if j=none then i+1 else i)) k*v (some (i,j),k))=0 := by
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Vert q) ≤ Fintype.card (Fin d) by
      unfold Vert;rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega)
  obtain ⟨w,li,last,side,same⟩ := build hq tag v alg
  refine ⟨w,li,last,fun i j => ?_⟩
  cases j with
  | none =>
    refine ⟨side (.inl i),?_⟩
    simpa only [crossing,add_sub_cancel_right,if_pos rfl] using side (.inr (i+1))
  | some j =>
    simp only [reduceCtorEq,if_false]
    exact ⟨same (.inl i) j,same (.inr i) j⟩

omit [NeZero q] in
theorem card (hd : 2≤d) : Fintype.card (Rows q d) = q*(d-1)+1 := by
  unfold Rows;rw [Fintype.card_option,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,Fintype.card_fin,show d-2+1=d-1 by omega]

end
end DirectStar52
#print axioms DirectStar52.build
#print axioms DirectStar52.actual
#print axioms DirectStar52.card

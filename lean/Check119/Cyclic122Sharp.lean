import Check119.Cyclic122Certificate
import Check119.Cyclic122Preset
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
def lim (D k : ℕ) := (D+k)/2
def cutoff (D k : ℕ) := if k=D then 4*D else D+k-1+2*lim D k

theorem selected (l n : ℕ) (hl : 1 ≤ l) (size : n ≤ 4*l) :
    ∃ T : Finset Node,T.card=n ∧ none ∉ T ∧ ∃ p q : Pol,p.natDegree ≤ l ∧ q.natDegree ≤ l ∧
      four p q ≠ 0 ∧ ∀ x ∈ T,hit l p q x := by
  obtain ⟨p,q,dp,dq,nz,A,a,h⟩ := preset_points l hl
  obtain ⟨B,b,w⟩ := exists_subset_card_eq (size.trans_eq a.symm)
  refine ⟨B.image some,by rw [card_image_of_injective _ (Option.some_injective ℝ),w],by simp,
    p,q,dp,dq,nz,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have z := h y (b hy)
  simp only [four,eval_mul,eval_add,eval_sub] at z
  exact z

theorem sharp (D k : ℕ) (hd : 2 ≤ D) (hk : 1 ≤ k) (h : k ≤ D) :
    ∃ T : Finset Node,T.card=cutoff D k ∧ none ∉ T ∧
      ∀ S : Finset Node,S.card ≤ 3*D+k-cutoff D k → ¬ Works D (T ∪ S) := by
  unfold cutoff
  split
  · rename_i e
    obtain ⟨T,c,hT,p,q,dp,dq,nz,z⟩ := selected D (4*D) (by omega) le_rfl
    refine ⟨T,c,hT,fun S n => ?_⟩
    rw [card_eq_zero.mp (show S.card=0 by omega),union_empty]
    exact full_bad dp dq nz T z
  rename_i ne
  let l := lim D k
  have lo : 1 ≤ l := by unfold l lim;omega
  have hi : l < D := by unfold l lim;omega
  obtain ⟨T,c,hT,p,q,dp,dq,nz,z⟩ := selected l (D+k-1+2*l) lo (by unfold l lim;omega)
  refine ⟨T,c,hT,fun S n => ?_⟩
  have e := unstoppable dp dq nz T z (show 1 ≤ D-l by omega) S
    (by change S.card ≤ 3*D+k-(D+k-1+2*l) at n; omega)
  rwa [Nat.add_sub_of_le hi.le] at e

theorem initial (D : ℕ) (hd : 2 ≤ D) :
    ∃ T : Finset Node,T.card=barrier D ∧ none ∉ T ∧
      ∀ S : Finset Node,S.card ≤ 3*D+1-barrier D → ¬ Works D (T ∪ S) := by
  simpa only [cutoff,if_neg (show 1 ≠ D by omega),Nat.add_sub_cancel,lim,barrier]
    using sharp D 1 hd le_rfl (by omega)
end Cyclic122
#print axioms Cyclic122.selected
#print axioms Cyclic122.sharp
#print axioms Cyclic122.initial

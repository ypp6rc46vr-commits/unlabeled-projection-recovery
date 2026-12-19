import Check119.Cyclic122Expand
import Check119.Cyclic122Sharp
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
variable {D m k l : ℕ} {T : Finset ℝ}
def Affine (T : Finset ℝ) : Finset Node := T.image some
def Bad (D m : ℕ) (T : Finset ℝ) := T.card=m ∧ ¬ Works D (Affine T)
def Forced (D k : ℕ) (T : Finset ℝ) := T.card=cutoff D k ∧
    ∀ S : Finset Node,S.card ≤ 3*D+k-cutoff D k → ¬ Works D (Affine T ∪ S)

theorem real_hit {x : ℝ} {p q : Pol} (z : eval x (four p q)=0) : hit l p q (some x) := by
  simp only [four,eval_mul,eval_add,eval_sub] at z
  exact z

theorem extend_bad (hd : 2 ≤ D) (a : 2*D+2 ≤ m) (b : m ≤ 4*D)
    (c : T.card=2*D+2) : ∃ U : Finset ℝ,Bad D m U ∧ T ⊆ U := by
  obtain ⟨U,V,u,v,⟨p,q,dp,dq,h,e⟩,⟨r,s,dr,ds,k,f⟩,z,x⟩ :=
    enlarge_two T (l:=1) (s:=D-1) le_rfl (by omega) (by omega)
  obtain ⟨W,i,j,w⟩ := exists_subsuperset_card_eq x (show T.card ≤ m by omega)
    (by rw [card_union_of_disjoint z];omega)
  refine ⟨W,⟨w,?_⟩,i⟩
  have z := product_bad dp dq dr ds h k (Affine W)
  rw [show 1+(D-1)=D by omega] at z
  apply z
  intro y hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  exact (mem_union.mp (j ht)).imp (fun g => real_hit (e t g)) (fun g => real_hit (f t g))

theorem extend_forced (hd : 2 ≤ D) (hk : 1 ≤ k) (h : k < D)
    (c : T.card=2*lim D k+1) :
    ∃ U : Finset ℝ,Forced D k U ∧ Covered (lim D k) U ∧ T ⊆ U := by
  have lo : 1 ≤ lim D k := by unfold lim;omega
  have hi : lim D k < D := by unfold lim;omega
  have e : cutoff D k = D+k-1+2*lim D k := if_neg h.ne
  obtain ⟨U,u,⟨p,q,dp,dq,n,z⟩,sub⟩ := enlarge T lo c
  obtain ⟨W,i,j,w⟩ := exists_subsuperset_card_eq sub (show T.card ≤ cutoff D k by omega)
    (by unfold lim at *;omega)
  refine ⟨W,⟨w,?_⟩,⟨p,q,dp,dq,n,fun t h => z t (j h)⟩,i⟩
  intro S a
  have g : ∀ x ∈ Affine W,hit (lim D k) p q x := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact real_hit (z t (j ht))
  have t := unstoppable dp dq n _ g (show 1 ≤ D-lim D k by omega) S (by omega)
  rwa [Nat.add_sub_of_le hi.le] at t
end Cyclic122
#print axioms Cyclic122.extend_bad
#print axioms Cyclic122.extend_forced

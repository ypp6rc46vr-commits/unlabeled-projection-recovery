import Check119.Cyclic122Interlace
import Mathlib.Data.Finset.Sort
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
def Covered (l : ℕ) (S : Finset ℝ) :=
  ∃ p q : Pol,p.natDegree ≤ l ∧ q.natDegree ≤ l ∧ four p q ≠ 0 ∧
    ∀ x ∈ S,eval x (four p q)=0
variable {l s : ℕ} {x : Fin (2*l+1) → ℝ}

theorem expand (m : StrictMono x) (hl : 1 ≤ l) :
    ∃ T : Finset ℝ,T.card=4*l ∧ Covered l T ∧
      (∀ i,x i ∈ T) ∧ ∀ y ∈ T,x 0 ≤ y ∧ y ≤ x (Fin.last (2*l)) := by
  obtain ⟨p,q,dp,dq,n,h,e⟩ := alternate m hl
  choose y u using e
  have mono : StrictMono y := by
    intro i j lt
    have a : hi i ≤ lo j := by change i.val+1 ≤ j.val;exact lt
    exact (u i).2.1.trans_le ((m.monotone a).trans (u j).1.le)
  have dis : Disjoint (univ.image x) (univ.image y) := by
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,e⟩ := mem_image.mp b
    have lt := m.lt_iff_lt.mp ((u j).1.trans_eq e)
    have gt := m.lt_iff_lt.mp (e.symm.trans_lt (u j).2.1)
    change j.val < i.val at lt
    change i.val < j.val+1 at gt
    omega
  refine ⟨univ.image x ∪ univ.image y,?_,⟨p,q,dp,dq,n,?_⟩,?_,?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injective _ m.injective,
      card_image_of_injective _ mono.injective,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  · intro z hz
    rcases mem_union.mp hz with a|a
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a;exact h i
    obtain ⟨i,_,rfl⟩ := mem_image.mp a;exact (u i).2.2
  · exact fun i => mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i)))
  intro z hz
  have lim (i) : x 0 ≤ x i ∧ x i ≤ x (Fin.last (2*l)) :=
    ⟨m.monotone (Fin.zero_le i),m.monotone (Fin.le_last i)⟩
  rcases mem_union.mp hz with a|a
  · obtain ⟨i,_,rfl⟩ := mem_image.mp a;exact lim i
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  exact ⟨(lim _).1.trans (u i).1.le,(u i).2.1.le.trans (lim _).2⟩

theorem enlarge (S : Finset ℝ) (hl : 1 ≤ l) (c : S.card=2*l+1) :
    ∃ T : Finset ℝ,T.card=4*l ∧ Covered l T ∧ S ⊆ T := by
  obtain ⟨T,z,b,h,_⟩ := expand (S.orderEmbOfFin c).strictMono hl
  exact ⟨T,z,b,by rw [←image_orderEmbOfFin_univ S c];exact image_subset_iff.mpr fun i _ => h i⟩

theorem enlarge_two (S : Finset ℝ) (hl : 1 ≤ l) (hs : 1 ≤ s) (c : S.card=2*(l+s)+2) :
    ∃ U V : Finset ℝ,U.card=4*l ∧ V.card=4*s ∧ Covered l U ∧ Covered s V ∧
       Disjoint U V ∧ S ⊆ U ∪ V := by
  let z := S.orderEmbOfFin c
  let a := fun i : Fin (2*l+1) => z ⟨i.val,by omega⟩
  let b := fun i : Fin (2*s+1) => z ⟨2*l+1+i.val,by omega⟩
  have ma : StrictMono a := fun _ _ h => z.strictMono h
  have mb : StrictMono b := fun _ _ h => z.strictMono (Nat.add_lt_add_left h _)
  obtain ⟨U,u,p,h,k⟩ := expand ma hl
  obtain ⟨V,v,q,e,t⟩ := expand mb hs
  refine ⟨U,V,u,v,p,q,disjoint_left.mpr ?_,?_⟩
  · intro r hr jr
    have lt : a (Fin.last (2*l)) < b 0 := z.strictMono (by simp)
    exact lt.not_ge ((t _ jr).1.trans (k _ hr).2)
  intro y hy
  have mem : y ∈ Set.range z := by rw [show Set.range z=_ from range_orderEmbOfFin S c];exact hy
  obtain ⟨i,rfl⟩ := mem
  by_cases f : i.val < 2*l+1
  · exact mem_union.mpr (Or.inl (h ⟨i.val,f⟩))
  have m := e ⟨i.val-(2*l+1),by omega⟩
  unfold b at m
  rw [show (⟨2*l+1+(i.val-(2*l+1)),_⟩ : Fin (2*(l+s)+2)) = i from Fin.ext (by simp;omega)] at m
  exact mem_union.mpr (Or.inr m)
end Cyclic122
#print axioms Cyclic122.expand
#print axioms Cyclic122.enlarge
#print axioms Cyclic122.enlarge_two

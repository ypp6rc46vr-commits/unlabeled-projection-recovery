import Check119.Spin51Plane
set_option maxHeartbeats 1200000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}

open Finset
variable {I : Type} [Fintype I] {σ : I → P50.Perm 4}

abbrev plane (O : F51.Sub) (g : P50.Perm 4) := O ⊓ L g

theorem expandTop (A : F51.Sub) : Gen ⊤ A :=
  ⟨A,fun _ _ _ => ⟨IntermediateField.mem_top,IntermediateField.mem_top⟩,span_eq A⟩

theorem transversal {g h k : P50.Perm 4} (baseO : base ≤ O) (iso : O ≤ perp O)
    (size : count O=5) (a : count (plane O g)=3) (b : count (plane O h)=3)
    (c : count (plane O k)=3) (ab : 5 ≤ count (plane O g ⊔ plane O h))
    (ac : 5 ≤ count (plane O g ⊔ plane O k)) (bc : 5 ≤ count (plane O h ⊔ plane O k)) :
    Budget O 3 := by
  obtain ⟨H,_,ah,ho,d⟩ := shave (expandTop (plane O g)) (expandTop O) inf_le_left (by omega)
  have t : count H=4 := by omega
  have bn : ¬ plane O h ≤ H := fun e => by have := F51.mono (sup_le ah e);omega
  have cn : ¬ plane O k ≤ H := fun e => by have := F51.mono (sup_le ah e);omega
  have diff : H ⊓ plane O h ≠ H ⊓ plane O k := by
    intro eq
    have sub : H ⊓ plane O h ≤ plane O h ⊓ plane O k :=
      le_inf inf_le_right (by rw [eq];exact inf_le_right)
    have := F51.mono sub
    have := plus (plane O h) (plane O k)
    have := plus H (plane O h)
    have := F51.mono (sup_le ho (show plane O h ≤ O from inf_le_left))
    omega
  have s := insideTwo (ho.trans (iso.trans (anti ho))) inf_le_right
    (le_inf baseO (base_L g)) ah a t
  exact twoMore iso ho inf_le_right inf_le_right inf_le_left inf_le_left bn cn b c diff t size s

theorem triple {g h k : P50.Perm 4} (iso : O ≤ perp O) (size : count O=5)
    (a : count (plane O g)=3) (b : count (plane O h)=3) (c : count (plane O k)=3)
    (pair : count (plane O g ⊔ plane O h)=4)
    (total : 5 ≤ count (plane O g ⊔ plane O h ⊔ plane O k)) : Budget O 3 := by
  have le : plane O g ⊔ plane O h ≤ O := sup_le inf_le_left inf_le_left
  have s := insideOne (le.trans (iso.trans (anti le))) inf_le_right inf_le_right a b pair rfl
  have nc : ¬ plane O k ≤ plane O g ⊔ plane O h := fun e => by
    rw [sup_eq_left.mpr e] at total;omega
  exact oneMore iso le inf_le_right inf_le_left nc c pair size s


omit [Fintype I] in
theorem lowerPair {i j : I} (ne : i≠j)
    (contact : ∀ i,count (plane O (σ i))=3)
    (distinct : Function.Injective (fun i => plane O (σ i))) :
    4 ≤ count (plane O (σ i) ⊔ plane O (σ j)) := by
  have lt : plane O (σ i) < plane O (σ i) ⊔ plane O (σ j) := by
    refine lt_iff_le_not_ge.mpr ⟨le_sup_left,fun e => ne (distinct (Eq.symm ?_))⟩
    exact eq_of_le_of_finrank_eq (le_sup_right.trans e) ((contact j).trans (contact i).symm)
  have m : count (plane O (σ i)) < count (plane O (σ i) ⊔ plane O (σ j)) :=
    finrank_lt_finrank_of_lt lt
  rw [contact] at m
  exact m

theorem four (baseO : base ≤ O) (self : perp O=O) (size : count O=5)
    (σ : I → P50.Perm 4) (contact : ∀ i,count (O ⊓ L (σ i))=3)
    (distinct : Function.Injective (fun i => O ⊓ L (σ i)))
    (general : ∀ i j k,i≠j → i≠k → j≠k →
      5 ≤ count ((O ⊓ L (σ i)) ⊔ (O ⊓ L (σ j)) ⊔ (O ⊓ L (σ k)))) (n : 3 ≤ Fintype.card I) :
    Price O 3 := by
  apply pay self size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card I by simpa)
  let i := e 0
  let j := e 1
  let k := e 2
  have ij : i ≠ j := e.injective.ne (by decide : (0:Fin 3)≠1)
  have ik : i ≠ k := e.injective.ne (by decide : (0:Fin 3)≠2)
  have jk : j ≠ k := e.injective.ne (by decide : (1:Fin 3)≠2)
  have aux (u v w : I) (uv : u≠v) (uw : u≠w) (vw : v≠w) :
      Budget O 3 ∨ 5 ≤ count (plane O (σ u) ⊔ plane O (σ v)) := by
    have q := lowerPair uv contact distinct
    by_cases a : count (plane O (σ u) ⊔ plane O (σ v))=4
    · exact Or.inl (triple self.ge size (contact u) (contact v) (contact w) a (general _ _ _ uv uw vw))
    exact Or.inr (by omega)
  rcases aux i j k ij ik jk with s|a
  · exact s
  rcases aux i k j ik ij jk.symm with s|b
  · exact s
  rcases aux j k i jk ij.symm ik.symm with s|c
  · exact s
  exact transversal baseO self.ge size (contact i) (contact j) (contact k) a b c

end
end Spin51
#print axioms Spin51.expandTop
#print axioms Spin51.transversal
#print axioms Spin51.triple
#print axioms Spin51.lowerPair
#print axioms Spin51.four

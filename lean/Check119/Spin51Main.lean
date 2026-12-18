import Check119.Spin51Shared
set_option maxHeartbeats 1200000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}

open Finset
variable {I : Type} [Fintype I] {σ : I → P50.Perm 4}


theorem differentCuts (σ : I → P50.Perm 4) (cap : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ 2)
    (S : Finset I) (n : 5 ≤ S.card) (contact : ∀ i,count (plane O (σ i))=3)
    (ho : H ≤ O) (dim : count H=4) (size : count O=5) :
    ∃ k ∈ S, ∃ l ∈ S,H ⊓ plane O (σ k) ≠ H ⊓ plane O (σ l) := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨k,hk,?_⟩
  by_contra! same
  have low : H ⊓ plane O (σ k) ≤ base := by
    intro x hx
    exact constant σ cap S n (fun i hi => (show x ∈ H ⊓ plane O (σ i) from
      (same i hi).le hx).2.2)
  have := F51.mono low
  have := plus H (plane O (σ k))
  have := F51.mono (sup_le ho (show plane O (σ k) ≤ O from inf_le_left))
  have := contact k
  have : count base=1 := base_dim
  omega

theorem seven (baseO : base ≤ O) (self : perp O=O) (size : count O=5)
    (σ : I → P50.Perm 4) (contact : ∀ i,count (O ⊓ L (σ i))=3)
    (distinct : Function.Injective (fun i => O ⊓ L (σ i)))
    (general : ∀ i j k,i≠j → i≠k → j≠k →
      5 ≤ count ((O ⊓ L (σ i)) ⊔ (O ⊓ L (σ j)) ⊔ (O ⊓ L (σ k)))) (n : 7 ≤ Fintype.card I)
    (cap : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ 2) : Price O 2 := by
  classical
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => σ i 0)
    (by rw [Fintype.card_fin];omega)
  let H := plane O (σ i) ⊔ plane O (σ j)
  have ho : H ≤ O := sup_le inf_le_left inf_le_left
  have dim : count H=4 := by
    have hi := meetEdge baseO self size (contact i) (contact j) eq
    have lo := lowerPair ne contact distinct
    unfold H
    omega
  have b := insideOne (ho.trans (self.ge.trans (anti ho))) inf_le_right inf_le_right
    (contact i) (contact j) dim rfl
  let S := (univ.erase i).erase j
  have card : S.card=Fintype.card I-2 := by simp [S,card_erase_of_mem,ne.symm,Nat.sub_sub]
  have outsideS (k) (hk : k ∈ S) : ¬ plane O (σ k) ≤ H := by
    have g : 5 ≤ count (H ⊔ plane O (σ k)) :=
      general i j k ne (mem_erase.mp (mem_erase.mp hk).2).1.symm (mem_erase.mp hk).1.symm
    intro le
    rw [sup_eq_left.mpr le] at g
    omega
  obtain ⟨k,hk,l,hl,diff⟩ := differentCuts σ cap S (by omega) contact ho dim size
  exact pay self size (twoMore self.ge ho inf_le_right inf_le_right inf_le_left inf_le_left
    (outsideS k hk) (outsideS l hl) (contact k) (contact l) diff dim size b)

end
end Spin51
#print axioms Spin51.differentCuts
#print axioms Spin51.seven

import Check119.OARankFamily
import Check119.OADistanceRank
namespace OARankStep119

open OAUniform119 Finset OADistance119 Matrix Function

theorem unmark {H J Q : Type} [Fintype J] [Field Q] {m : ℕ} {β : J → Fin m}
    (h : Injective β) (x : Fin m → H → Q) :
    (Matrix.of fun i j => x (β j) i).rank =
      (Matrix.of fun i (j : {j // mark β j = true}) => x j.val i).rank := by
  let e := Equiv.subtypeEquivRight (p := fun i => mark β i = true)
    (q := fun i => i ∈ Set.range β) (fun i => by simp [mark])
  let f := (Equiv.ofInjective β h).trans e.symm
  exact Matrix.rank_submatrix (Matrix.of fun i (j : {j // mark β j = true}) => x j.val i)
    (Equiv.refl _) f

abbrev OuterM (t m : ℕ) (Q : Type) := Matrix (Fin (4*t)) (Fin m) Q
abbrev SeedM (t : ℕ) (Q : Type) := Matrix (Fin (18*t)) (Fin (128*t) ⊕ Fin (8*t)) Q
def prefixRows (t : ℕ) := Fin.castLEEmb (show 3*t ≤ 4*t by omega)

def OuterChosen {Q : Type} [Field Q] [Fintype Q] {t m : ℕ} (M : OuterM t m Q) :=
  Greedy m (failures (outerRows (t:=t)) outerGoal (fun _ => ⊥) outerCols)
    (fun j i => M i j)

def SeedChosen {Q : Type} [Field Q] [Fintype Q] {t : ℕ} (A : SeedM t Q) :=
  Greedy (128*t+8*t) (failures (fun _ : Seed t => Function.Embedding.refl (Fin (18*t)))
    seedGoal (fun _ => ⊥) seedCols) (fun j i => A i (finSumFinEquiv.symm j))

theorem outer_chosen (Q : Type) [Field Q] [Fintype Q] (m t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hq : 16*m^2 < Fintype.card Q*t^2) :
    ∃ M : OuterM t m Q, OuterChosen M ∧
      (∀ T : Finset (Fin m), T.card = t →
        ((M.submatrix (prefixRows t) id).submatrix id ((↑) : ↥T → Fin m)).rank = T.card) ∧
      (∀ T : Finset (Fin m), T.card = 8*t →
        (M.submatrix id ((↑) : ↥T → Fin m)).rank = Fintype.card (Fin (4*t))) := by
  obtain ⟨x,hx,h⟩ := choose_outer Q m t ht hm hq
  refine ⟨Matrix.of fun i j => x j i,hx,?_,?_⟩
  · intro T hT
    let a : Subsets m t := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩
    rw [hT]
    exact (unmark (β := fun i : ↥T => i.val) Subtype.val_injective
      (fun j i => x j (prefixRows t i))).trans (h (.inl a))
  · intro T hT
    let b : Subsets m (8*t) := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩
    rw [Fintype.card_fin]
    exact (unmark (β := fun i : ↥T => i.val) Subtype.val_injective x).trans (h (.inr b))

theorem seed_chosen (Q : Type) [Field Q] [Fintype Q] (t : ℕ) (ht : 1 ≤ t) :
    ∃ A : SeedM t Q, SeedChosen A ∧
      (∀ T : Finset (Fin (128*t)), T.card = t →
        (A.submatrix id (joint T)).rank = t + Fintype.card (Fin (8*t))) ∧
      (∀ T : Finset (Fin (128*t)), T.card = 112*t →
        (A.submatrix id (fun i : ↥T => Sum.inl i.val)).rank = Fintype.card (Fin (18*t))) := by
  obtain ⟨x,hx,h⟩ := choose_seed Q t ht Fintype.one_lt_card
  refine ⟨Matrix.of fun i j => x (finSumFinEquiv j) i,?_,?_,?_⟩
  · simpa only [SeedChosen,of_apply,Equiv.apply_symm_apply] using hx
  · intro T hT
    let a : Subsets (128*t) t := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩
    rw [Fintype.card_fin,show t + 8*t = 9*t by omega]
    exact (unmark (β := small a) (finSumFinEquiv.injective.comp (OARandom119.joint_inj T)) x).trans
      (h (.inl a))
  · intro T hT
    let b : Subsets (128*t) (112*t) := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩
    rw [Fintype.card_fin]
    exact (unmark (β := large b) (fun _ _ e => Subtype.ext (Sum.inl.inj
      (finSumFinEquiv.injective e))) x).trans (h (.inr b))

theorem main_greedy_rank {P : Type} [Fintype P] [DecidableEq P]
    (K : P → Type) [∀ p,Field (K p)] [∀ p,Fintype (K p)] [∀ p,DecidableEq (K p)]
    (Q : Type) [Field Q] [Fintype Q] [DecidableEq Q] {t m : ℕ}
    (ht : 1 ≤ t) (hm : 256*t ≤ m) (hq : 16*m^2 < Fintype.card Q*t^2)
    (hn : 2 ≤ Fintype.card (∀ p,K p)) (hd : Fintype.card (∀ p,K p) ∣ Fintype.card Q - 1)
    (cut : (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)^32 <
      (Fintype.card (∀ p,K p))^(7*m)) :
    ∃ (M : OuterM t m Q) (A : ∀ p, SeedM t (K p)) (last : Fin (4*t))
      (slot : (Fin (3*t) → Q) → Fin m → Fin (8*t)) (φ : Fin m → Q → ∀ p,K p),
      OuterChosen M ∧ (∀ p, SeedChosen (A p)) ∧
      DistinctSlots (encode (M.submatrix (prefixRows t) id)) (M last) slot ∧ Balanced (M last) φ ∧
      ArraySpec t (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)
        (OAUniform119.output (encode (M.submatrix (prefixRows t) id)) (M last)
          (masks K A (cycle ht (finCongr (Fintype.card_fin m).symm) (Equiv.refl _)))
          (replacements K A) slot φ) := by
  let α := prefixRows t
  let last : Fin (4*t) := ⟨4*t - 1,by omega⟩
  have hlast : last ∉ Set.range α := by
    rintro ⟨i,hi⟩
    have e : i.val = 4*t - 1 := congrArg Fin.val hi
    omega
  have high : 16 < Fintype.card Q := by
    by_contra! le
    exact hq.not_ge ((Nat.mul_le_mul_right _ le).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  obtain ⟨M,hmx,hC,hM⟩ := outer_chosen Q m t ht (by omega) hq
  choose A hax hA hB using fun p => seed_chosen (K p) t ht
  obtain ⟨slot,φ,hs,hφ,spec⟩ := main_of_rank K ht (by rwa [Fintype.card_fin])
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
    M α last hlast A hC hM hA hB high hn hd (by rwa [Fintype.card_fin])
    (finCongr (Fintype.card_fin _).symm) (Equiv.refl _)
  exact ⟨M,A,last,slot,φ,hmx,hax,hs,hφ,spec⟩

end OARankStep119
#print axioms OARankStep119.unmark
#print axioms OARankStep119.outer_chosen
#print axioms OARankStep119.seed_chosen
#print axioms OARankStep119.main_greedy_rank

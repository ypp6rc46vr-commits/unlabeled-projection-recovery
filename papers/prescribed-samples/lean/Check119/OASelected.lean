import Check119.OAEnumerate
namespace OAEnumerate119
open OARankStep119 OARankDP119 Finset Function OAUniform119 Matrix
variable {Q : Type} [Field Q] [Fintype Q] [DecidableEq Q] (e : Q ≃ Fin (Fintype.card Q))

def selectedOuter (m t : ℕ) : OuterM t m Q :=
  let x := outerData e m t
  Matrix.of fun i j => x j i

def selectedSeed (t : ℕ) : SeedM t Q :=
  let x := seedData e t
  Matrix.of fun i j => x (finSumFinEquiv j) i

theorem checked_outer (m t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hq : 16*m^2 < Fintype.card Q*t^2) :
    let M := selectedOuter e m t
    OuterChosen M ∧
      (∀ T : Finset (Fin m), T.card = t →
        ((M.submatrix (prefixRows t) id).submatrix id ((↑) : ↥T → Fin m)).rank = T.card) ∧
      (∀ T : Finset (Fin m), T.card = 8*t →
        (M.submatrix id ((↑) : ↥T → Fin m)).rank = Fintype.card (Fin (4*t))) := by
  have cover : ∀ c, c ∈ (0 : Fin (4*t) → Q) :: vectors e (4*t) :=
    fun c => List.mem_cons_of_mem _ (vectors_mem e _ c)
  let x := outerData e m t
  have hx : OuterChosen (selectedOuter e m t) := by
    unfold OuterChosen selectedOuter outerData
    rw [outer_eq]
    exact matrix_greedy _ _ _ _ _ (tests_complete _ _ _) cover _ _
  have h : ∀ j : Outer m t, (Matrix.of (fun (i : Fin (height j))
      (k : {k // outerCols j k = true}) => x k.val (outerRows j i))).rank = outerGoal j := by
    unfold x outerData
    rw [outer_eq]
    refine matrix_correct _ _ _ _ _ (tests_complete _ _ _) cover _ _ ?_
    refine initial Q outerRows outerGoal outerCols (2*t) (4*t) ?_ ?_ ?_
    · intro a
      have w : Width (outerCols (Sum.inl a : Outer m t)) = t :=
        (width_mark (β:=fun i : ↥a.val => i.val) Subtype.val_injective).trans (subset_size a)
      rw [w,Fintype.card_fin]
      simp [outerGoal,height]; omega
    · intro b
      have w : Width (outerCols (Sum.inr b : Outer m t)) = 8*t :=
        (width_mark (β:=fun i : ↥b.val => i.val) Subtype.val_injective).trans (subset_size b)
      rw [w,Fintype.card_fin]
      simp [outerGoal,height]; omega
    rw [subset_count,subset_count,show 2*t+4*t = 6*t by omega]
    exact OADistance119.outer_test _ _ _ ht hm hq
  refine ⟨hx,?_,?_⟩
  · intro T hT
    let a : Subsets m t := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩
    rw [hT]
    exact (unmark (β := fun i : ↥T => i.val) Subtype.val_injective
      (fun j i => x j (prefixRows t i))).trans (h (.inl a))
  · intro T hT
    let b : Subsets m (8*t) := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩
    rw [Fintype.card_fin]
    exact (unmark (β := fun i : ↥T => i.val) Subtype.val_injective x).trans (h (.inr b))

theorem checked_seed (t : ℕ) (ht : 1 ≤ t) :
    let A := selectedSeed e t
    SeedChosen A ∧
      (∀ T : Finset (Fin (128*t)), T.card = t →
        (A.submatrix id (joint T)).rank = t + Fintype.card (Fin (8*t))) ∧
      (∀ T : Finset (Fin (128*t)), T.card = 112*t →
        (A.submatrix id (fun i : ↥T => Sum.inl i.val)).rank = Fintype.card (Fin (18*t))) := by
  have cover : ∀ c, c ∈ (0 : Fin (18*t) → Q) :: vectors e (18*t) :=
    fun c => List.mem_cons_of_mem _ (vectors_mem e _ c)
  let x := seedData e t
  let α := fun _ : Seed t => Embedding.refl (Fin (18*t))
  have hx : SeedChosen (selectedSeed e t) := by
    unfold SeedChosen selectedSeed seedData
    rw [seed_eq]
    simpa only [of_apply,Equiv.apply_symm_apply] using
      matrix_greedy α seedGoal _ _ _ (tests_complete _ _ _) cover _ seedCols
  have h : ∀ j : Seed t, (Matrix.of (fun (i : Fin (18*t))
      (k : {k // seedCols j k = true}) => x k.val i)).rank = seedGoal j := by
    unfold x seedData
    rw [seed_eq]
    refine matrix_correct α seedGoal _ _ _ (tests_complete _ _ _) cover _ _ ?_
    refine initial Q α seedGoal seedCols (9*t) (94*t) ?_ ?_ ?_
    · intro a
      have w : Width (seedCols (Sum.inl a : Seed t)) = 9*t := by
        change Width (mark (small a)) = _
        rw [width_mark (β := small a) (finSumFinEquiv.injective.comp (OARandom119.joint_inj a.val)),
          Fintype.card_sum,subset_size a,Fintype.card_fin]
        omega
      rw [w,Fintype.card_fin]
      simp [seedGoal]; omega
    · intro b
      have w : Width (seedCols (Sum.inr b : Seed t)) = 112*t :=
        (width_mark (β := large b) fun _ _ e => Subtype.ext (Sum.inl.inj
          (finSumFinEquiv.injective e))).trans (subset_size b)
      rw [w,Fintype.card_fin]
      simp [seedGoal]; omega
    rw [subset_count,subset_count,show 9*t+94*t=103*t by omega]
    exact OADistance119.seed_test _ _ ht Fintype.one_lt_card
  refine ⟨hx,?_,?_⟩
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

end OAEnumerate119
#print axioms OAEnumerate119.checked_outer
#print axioms OAEnumerate119.checked_seed

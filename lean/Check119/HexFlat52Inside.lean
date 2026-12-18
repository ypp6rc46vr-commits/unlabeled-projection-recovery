import Check119.HexFlat52Grid
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HexFlat52
open Hex52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}


theorem complete {J H D : Hex52.Sub} (u : Fin 3 → Pair 5) (g : Fin 3 → Perm 5)
    (sp : J ⊔ span ℝ (Set.range u)=H)
    (jg : ∀ i,J ≤ L (g i)) (axes : ∀ i j,j≠i → u j ∈ L (g i))
    (sum : J ⊔ D=H) (ok : Aligned (left D) (right D)) : Aligned (left H) (right H) := by
  apply glue (left J) (right J)
  intro z
  by_cases n : Fintype.card (Part (left J) z) ≤ 3
  · exact small_block u g sp jg axes z n
  have good (w : J → ℝ) (ne : w≠z) :
      Aligned (fun i : Part (left J) w => left D i.val) (fun i : Part (right J) w => right D i.val) := by
    obtain ⟨e,h⟩ := small_block u g sp jg axes w (tiny (left J) z w (by omega) ne)
    exact ⟨e,fun i => submatch (h i) (le_sup_right.trans sum.le)⟩
  obtain ⟨e,h⟩ := extract (left J) (right J) (left D) (right D) z ok good
  exact ⟨e,fun i => joinmatch (i.property.trans (e i).property.symm) (h i) sum⟩

theorem nontriv {J : Hex52.Sub} (dim : count J=2) (s : Perm 5) (js : J ≤ L s)
    (z : J → ℝ) : ∃ i,left J i ≠ z := by
  by_contra! h
  let F : J →ₗ[ℝ] ℝ := { toFun := fun x => x.val.1 0
                         map_add' := fun _ _ => rfl
                         map_smul' := fun _ _ => rfl }
  have inj : Function.Injective F := by
    intro x y e
    have eq (i) : x.val.1 i=y.val.1 i := by
      change left J i x=left J i y
      rw [h i,←h 0];exact e
    apply Subtype.ext
    refine Prod.ext (funext eq) ?_
    funext j
    obtain ⟨i,rfl⟩ := s.surjective j
    rw [←(graph _ _).mp (js x.property),←(graph _ _).mp (js y.property),eq]
  have q := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_self] at q
  unfold count at dim;omega

variable {d : ℕ} {X Y : Side 5 d}

theorem bad (cx : ∑ i,X i=0) (r : dim X Y=6) (no : ∀ p,rank X Y p ≠ 1) :
    ¬ Aligned (left (K X Y)) (right (K X Y)) := by
  rintro ⟨p,h⟩
  have l : K X Y ≤ L p := match_iff.mpr h
  have a := intersect X Y p
  rw [inf_eq_left.mpr l] at a
  have := dimK X Y cx
  exact no p (by omega)

theorem inside (cx : ∑ i,X i=0) (r : dim X Y=6) (no : ∀ p,rank X Y p ≠ 1)
    (J : Hex52.Sub) (u : Fin 3 → Pair 5) (g : Fin 3 → Perm 5)
    (sp : J ⊔ span ℝ (Set.range u)=K X Y)
    (jg : ∀ i,J ≤ L (g i)) (axes : ∀ i j,j≠i → u j ∈ L (g i))
    (s : Perm 5) (b : rank X Y s=2) : J ≤ L s := by
  by_contra n
  let D := dual X Y s
  have dk : D ≤ K X Y := inf_le_left
  have dl : D ≤ L s := inf_le_right
  have lt : D < J ⊔ D := lt_of_le_not_ge le_sup_right
    (fun e => n ((le_sup_left.trans e).trans dl))
  have sum : J ⊔ D=K X Y := by
    apply eq_of_le_of_finrank_le (sup_le (le_sup_left.trans sp.le) dk)
    have : count D < count (J ⊔ D) := finrank_lt_finrank_of_lt lt
    have : rank X Y s + count D=6 := count_dual X Y s
    have : dim X Y + count (K X Y)=11 := dimK X Y cx
    change count _ ≤ count _
    omega
  exact bad cx r no (complete u g sp jg axes sum ⟨s,match_iff.mp dl⟩)

theorem small (cx : ∑ i,X i=0) (r : dim X Y=6) (no : ∀ p,rank X Y p ≠ 1)
    (J : Hex52.Sub) (u : Fin 3 → Pair 5) (g : Fin 3 → Perm 5)
    (sp : J ⊔ span ℝ (Set.range u)=K X Y)
    (jg : ∀ i,J ≤ L (g i)) (axes : ∀ i j,j≠i → u j ∈ L (g i))
    (size : count J=2) :
    ∃ i,(univ.filter fun j : Fin 6 => ∀ x ∈ J,x.1 j=x.1 i).card ≤ 2 := by
  apply by_contradiction
  intro n
  apply bad cx r no
  apply glue (left J) (right J)
  intro z
  apply small_block u g sp jg axes
  by_contra! big
  obtain ⟨i,ne⟩ := nontriv size _ (jg 0) z
  have dj : Disjoint (univ.filter fun j => left J j=z)
      (univ.filter fun j : Fin 6 => ∀ x ∈ J,x.1 j=x.1 i) := by
    apply disjoint_left.mpr
    intro j p q
    have e : left J j=left J i := funext fun x => (mem_filter.mp q).2 _ x.property
    exact ne (e.symm.trans (mem_filter.mp p).2)
  have v := card_le_univ ((univ.filter fun j => left J j=z) ∪
      (univ.filter fun j : Fin 6 => ∀ x ∈ J,x.1 j=x.1 i))
  rw [card_union_of_disjoint dj,Fintype.card_fin] at v
  rw [Fintype.card_subtype] at big
  exact n ⟨i,by omega⟩

end
end HexFlat52
#print axioms HexFlat52.complete
#print axioms HexFlat52.nontriv
#print axioms HexFlat52.bad
#print axioms HexFlat52.inside
#print axioms HexFlat52.small

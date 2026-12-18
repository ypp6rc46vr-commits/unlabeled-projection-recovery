import Check119.HeptFlat52Grid
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HeptFlat52
open Hept52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
open HexFlat52 (Part Aligned glue cardinal)
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}


theorem complete {J H D : Hept52.Sub} (u : Fin 3 → Pair 6) (g : Fin 3 → Perm 6)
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

variable {d : ℕ} {X Y : Side 6 d}

theorem bad (cx : ∑ i,X i=0) (r : dim X Y=7) (no : ∀ p,rank X Y p ≠ 1) :
    ¬ Aligned (left (K X Y)) (right (K X Y)) := by
  rintro ⟨p,h⟩
  have l : K X Y ≤ L p := match_iff.mpr h
  have a := intersect X Y p
  rw [inf_eq_left.mpr l] at a
  have := dimK X Y cx
  exact no p (by omega)

theorem inside (cx : ∑ i,X i=0) (r : dim X Y=7) (no : ∀ p,rank X Y p ≠ 1)
    (J : Hept52.Sub) (u : Fin 3 → Pair 6) (g : Fin 3 → Perm 6)
    (sp : J ⊔ span ℝ (Set.range u)=K X Y)
    (jg : ∀ i,J ≤ L (g i)) (axes : ∀ i j,j≠i → u j ∈ L (g i))
    (s : Perm 6) (b : rank X Y s=2) : J ≤ L s := by
  by_contra n
  let D := dual X Y s
  have dk : D ≤ K X Y := inf_le_left
  have dl : D ≤ L s := inf_le_right
  have lt : D < J ⊔ D := lt_of_le_not_ge le_sup_right
    (fun e => n ((le_sup_left.trans e).trans dl))
  have sum : J ⊔ D=K X Y := by
    apply eq_of_le_of_finrank_le (sup_le (le_sup_left.trans sp.le) dk)
    have : count D < count (J ⊔ D) := finrank_lt_finrank_of_lt lt
    have : rank X Y s + count D=7 := count_dual X Y s
    have : dim X Y + count (K X Y)=13 := dimK X Y cx
    change count _ ≤ count _
    omega
  exact bad cx r no (complete u g sp jg axes sum ⟨s,match_iff.mp dl⟩)

theorem small (cx : ∑ i,X i=0) (r : dim X Y=7) (no : ∀ p,rank X Y p ≠ 1)
    (J : Hept52.Sub) (u : Fin 3 → Pair 6) (g : Fin 3 → Perm 6)
    (sp : J ⊔ span ℝ (Set.range u)=K X Y)
    (jg : ∀ i,J ≤ L (g i)) (axes : ∀ i j,j≠i → u j ∈ L (g i))
    (size : count J=3) :
    ∃ i,∀ j : Fin 7,(∀ x ∈ J,x.1 j=x.1 i) → j=i := by
  have big : ∃ z,(univ.filter fun i => left J i=z).card≥4 := by
    by_contra! n
    apply bad cx r no
    apply glue (left J) (right J)
    intro z
    apply small_block u g sp jg axes
    rw [Fintype.card_subtype]
    exact Nat.le_of_lt_succ (n z)
  have m : 3 ≤ (univ.image (left J)).card := size.ge.trans (image_size J _ (jg 0))
  obtain ⟨i,p⟩ := singleton (left J) (.inr ⟨m,big⟩)
  exact ⟨i,fun j h => p j (funext fun x => h x.val x.property)⟩

end
end HeptFlat52
#print axioms HeptFlat52.complete
#print axioms HeptFlat52.bad
#print axioms HeptFlat52.inside
#print axioms HeptFlat52.small

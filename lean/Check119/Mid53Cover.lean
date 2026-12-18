import Check119.Mid53Grid
set_option maxHeartbeats 1300000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem Fpush (a : A ≤ H) (n : count A=9)
    (y : count (F H A C ⊔ F H A B) ≤ 10) (z : count (F H A D ⊔ F H A B) ≤ 10)
    (t : 10 ≤ count (F H A C ⊔ F H A D)) : F H A B ≤ F H A C ⊔ F H A D := by
  by_cases big : 10 ≤ count (F H A C)
  · exact (Fcommon y big).trans le_sup_left
  have e : A=F H A C := eq_of_le_of_finrank_le (Fbase a C)
    (show count (F H A C) ≤ count A by omega)
  rw [←e,sup_eq_right.mpr (Fbase a _)] at t
  exact (Fcommon z t).trans le_sup_right

theorem Fgrid {V : Sub} (a : count A=9) (b : count B=9) (e : H=A ⊔ B)
    (hw : count H=11) (big : 9 ≤ count ((H ⊓ C) ⊔ (H ⊓ D)))
    (x : count (F H A C ⊔ F H A D) ≤ 10)
    (y : count (F H B C ⊔ F H B D) ≤ 10)
    (ac : count (F H A C ⊔ F H A V) ≤ 10) (ad : count (F H A D ⊔ F H A V) ≤ 10)
    (bc : count (F H B C ⊔ F H B V) ≤ 10) (bd : count (F H B D ⊔ F H B V) ≤ 10) :
    H ⊓ V ≤ H ⊓ (C ⊔ D) := by
  let P := F H A C ⊔ F H A D
  let Q := F H B C ⊔ F H B D
  let J := (H ⊓ C) ⊔ (H ⊓ D)
  have l : A ≤ H := le_sup_left.trans e.ge
  have r : B ≤ H := le_sup_right.trans e.ge
  have z : H ≤ P ⊔ Q := e.le.trans (sup_le_sup ((Fbase l C).trans le_sup_left) ((Fbase r C).trans le_sup_left))
  have s : J ≤ P ⊓ Q := le_inf (sup_le_sup (Fcross _ _ _) (Fcross _ _ _))
    (sup_le_sup (Fcross _ _ _) (Fcross _ _ _))
  have m := midSum P Q
  have n := mono s
  have t := mono z
  change count P ≤ 10 at x
  change count Q ≤ 10 at y
  change 9 ≤ count J at big
  have w := eq_of_le_of_finrank_le s (show count (P ⊓ Q) ≤ count J by omega)
  have av := Fpush l a ac ad (by change 10 ≤ count P;omega)
  have bv := Fpush r b bc bd (by change 10 ≤ count Q;omega)
  have u : H ⊓ V ≤ J := (le_inf ((Fcross _ _ _).trans av) ((Fcross _ _ _).trans bv)).trans w.ge
  exact u.trans (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))

theorem axisPair (hw : count H=11) (a : count C=9) (b : count D=9)
    (u : count (H ⊔ C)=12) (v : count (H ⊔ D)=12)
    (n : H ⊔ C≠H ⊔ D) (m : H ⊓ C≠H ⊓ D)
    (k : count (C ⊔ D)≤11) :
    9 ≤ count ((H ⊓ C) ⊔ (H ⊓ D)) ∧ count (H ⊓ (C ⊔ D))=9 ∧ count (C ⊔ D)=11 := by
  have h := midSum H C
  have j := midSum H D
  have b1 : H ⊓ C ≠ (H ⊓ C) ⊔ (H ⊓ D) := by
    intro e
    exact m (eq_of_le_of_finrank_le (le_sup_right.trans e.ge)
      (show count (H ⊓ C) ≤ count (H ⊓ D) by omega)).symm
  have s := midStrict le_sup_left b1
  have w := mono (show (H ⊓ C) ⊔ (H ⊓ D) ≤ H ⊓ (C ⊔ D) from
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  have := apart u v n
  have := midSum H (C ⊔ D)
  omega
end
end Seven53

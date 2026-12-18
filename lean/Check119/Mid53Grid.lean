import Check119.Mid53Cost
set_option maxHeartbeats 1500000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

def F (H A C : Sub) := (A ⊔ C) ⊓ H

theorem Fbase (a : A ≤ H) (C : Sub) : A ≤ F H A C := le_inf le_sup_left a
theorem Fcross (A H C : Sub) : H ⊓ C ≤ F H A C := le_inf (inf_le_right.trans le_sup_right) inf_le_left

theorem Fcount (H A C : Sub) (a : A ≤ H) (sz : count A=9) (t : count C=9) (hw : count H=11)
    (u : count (H ⊔ C)=12) :
    count (F H A C) + count (A ⊓ C)=17 := by
  have y := midSum (A ⊔ C) H
  rw [sup_comm _ H,←sup_assoc,sup_eq_left.mpr a] at y
  have := midSum A C
  unfold F
  omega

theorem apart (up : count (H ⊔ C)=12) (vp : count (H ⊔ D)=12)
    (ne : H ⊔ C≠H ⊔ D) : 13 ≤ count (H ⊔ (C ⊔ D)) := by
  have s : H ⊔ C ≤ H ⊔ (C ⊔ D) := sup_le_sup_left le_sup_left _
  have t : H ⊔ D ≤ H ⊔ (C ⊔ D) := sup_le_sup_left le_sup_right _
  by_contra! no
  exact ne ((eq_of_le_of_finrank_le s (show count (H ⊔ (C ⊔ D)) ≤ count (H ⊔ C) by omega)).trans
    (eq_of_le_of_finrank_le t (show count (H ⊔ (C ⊔ D)) ≤ count (H ⊔ D) by omega)).symm)

theorem Fdistinct (a : A ≤ H) (hw : count H=11) (up : count (H ⊔ C)=12)
    (vp : count (H ⊔ D)=12) (ne : H ⊔ C≠H ⊔ D) (lim : count (A ⊔ C ⊔ D) ≤ 12) :
    count (F H A C ⊔ F H A D) ≤ 10 := by
  have s : F H A C ⊔ F H A D ≤ (A ⊔ C ⊔ D) ⊓ H := by
    refine sup_le (inf_le_inf (show A ⊔ C ≤ A ⊔ C ⊔ D from le_sup_left) le_rfl)
      (inf_le_inf (sup_le (le_sup_left.trans le_sup_left) le_sup_right) le_rfl)
  have z := mono s
  have u := midSum (A ⊔ C ⊔ D) H
  rw [sup_comm _ H,sup_assoc,←sup_assoc H A,sup_eq_left.mpr a] at u
  rw [sup_assoc A C D] at z lim
  have := apart up vp ne
  omega

theorem Fsame (a : A ≤ H) (n : count A=9) (t : count (F H A C)≤10)
    (u : count (F H A D)≤10) (e : ∃ x : Dom,x ∈ F H A C ∧ x ∈ F H A D ∧ x ∉ A) :
    count (F H A C ⊔ F H A D) ≤ 10 := by
  obtain ⟨x,p,q,r⟩ := e
  have sz := midStrict (le_inf (Fbase a C) (Fbase a D)) (fun eq => r (eq.ge ⟨p,q⟩))
  have := midSum (F H A C) (F H A D)
  omega

theorem Fcommon (up : count (F H A C ⊔ F H A D) ≤ 10)
    (big : 10 ≤ count (F H A C)) : F H A D ≤ F H A C := by
  have eq : F H A C = F H A C ⊔ F H A D := eq_of_le_of_finrank_le le_sup_left (up.trans big)
  exact le_sup_right.trans eq.ge
end
end Seven53

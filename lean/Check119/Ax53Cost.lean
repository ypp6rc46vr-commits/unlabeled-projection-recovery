import Check119.Ax53NoThird
import Check119.Mid53Block
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem axisDim (a : rank X Y g=1) : count (dual X Y g)=6 := by
  have := count_dual X Y g;omega

theorem fourAxis (c : Case v X Y σ) (r : dim X Y=4)
    (a : rank X Y g=1) (b : rank X Y h=1) (ne : line X Y g≠line X Y h) :
    count (L g ⊓ L h)=3 ∧ count (L g ⊔ L h)=11 ∧
    L g ⊓ L h ≤ K X Y ∧ dual X Y g ⊔ dual X Y h=K X Y := by
  have small : count (L g ⊓ L h) ≤ 3 := by
    have q : 2*count (L g ⊓ L h) ≤ 7 := (P50Perm.disjoint_formula g h (c.separated a b ne)).1
    omega
  have x := axisDim a
  have y := axisDim b
  have z : count (K X Y)=9 := by
    have : dim X Y + count (K X Y)=13 := dimK X Y c.cx
    omega
  have u : dual X Y g ⊓ dual X Y h ≤ L g ⊓ L h := inf_le_inf inf_le_right inf_le_right
  have w : dual X Y g ⊔ dual X Y h ≤ K X Y := sup_le inf_le_left inf_le_left
  have := mono u
  have := mono w
  have := midSum (dual X Y g) (dual X Y h)
  have := midSum (L g) (L h)
  have : count (L g)=7 := dimL _
  have : count (L h)=7 := dimL _
  refine ⟨by omega,by omega,?_,eq_of_le_of_finrank_le w (show count (K X Y) ≤ count (dual X Y g ⊔ dual X Y h) by omega)⟩
  exact (eq_of_le_of_finrank_le u (show count (L g ⊓ L h) ≤ count (dual X Y g ⊓ dual X Y h)
    by omega)).ge.trans (inf_le_left.trans inf_le_left)

theorem axisGrow {n : ℕ} (ga : Gen E A) (gb : Gen E B) (gc : Gen E C)
    (da : count A=7) (db : count B=7) (dc : count C=5)
    (dh : count H=9) (ka : count (H ⊓ A)=6) (kb : count (H ⊓ B)=6)
    (join : count (A ⊔ B)=11) (ch : C ≤ H) (hw : H ≤ A ⊔ B) (thin : count (B ⊓ C) ≤ 3)
    (cost : trdeg ℚ E ≤ n) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤ ((n+1:ℕ):Cardinal) ∧ Gen F (H ⊓ A) := by
  let D := A ⊓ (B ⊔ C)
  have e : A ⊔ (B ⊔ H)=A ⊔ B := by rw [←sup_assoc,sup_eq_left.mpr hw]
  have m := midSum A (B ⊔ H)
  rw [e] at m
  have p := midSum H B
  rw [sup_comm H B] at p
  have sub : H ⊓ A ≤ A ⊓ (B ⊔ H) := le_inf inf_le_right (inf_le_left.trans le_sup_right)
  have same := eq_of_le_of_finrank_le sub (show count (A ⊓ (B ⊔ H)) ≤ count (H ⊓ A) by omega)
  have s : D ≤ H ⊓ A := (inf_le_inf_left A (sup_le_sup le_rfl ch)).trans same.ge
  have low : 5 ≤ count D := by
    have := midSum B C
    have t := midSum A (B ⊔ C)
    rw [←sup_assoc,sup_eq_left.mpr (ch.trans hw)] at t
    unfold D;omega
  obtain ⟨F,le,w,z⟩ := (ga.inf (gb.sup gc)).grow ga s inf_le_right cost
  refine ⟨F,le,w.trans (Nat.cast_le.mpr ?_),z⟩
  change n + (count (H ⊓ A)-count D)*(count A-count (H ⊓ A)) ≤ n+1
  rw [ka,da];omega
end
end Seven53

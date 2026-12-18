import Check119.Small51Base
import Check119.Axis51Rows
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Dual51
open P50 F51 Iso51 Module Submodule Algebra
noncomputable section
variable {H A B C : Sub} {g h l : Perm 4} {t u : ℕ}

def Fee (H : Sub) (t : ℕ) := ∃ E : FieldQ,Gen E H ∧ trdeg ℚ E ≤ (t:Cardinal)

theorem charge (a : ∀ E, Gen E A) (c : ∀ E, Gen E C) (ab : A ≤ B) (bc : B ≤ C)
    (low : t ≤ count A) (db : count B=4) (dc : count C=5) : Fee B (4-t) := by
  obtain ⟨E,z⟩ := Q122.rational_field
  obtain ⟨F,_,f,gen⟩ := (a E).grow (c E) ab bc z
  refine ⟨F,gen,f.trans (Nat.cast_le.mpr ?_)⟩
  unfold count at *
  rw [db,dc];simpa using Nat.sub_le_sub_left low 4

theorem forced (dg : count (H ⊓ L g)=4) (ng : ¬ L g ≤ H ⊔ L l) :
    L g ⊓ L l ≤ H ⊓ L g := by
  rw [Low51.fixed (dimL g) dg inf_le_right (inf_le_left.trans le_sup_left) ng]
  exact inf_le_inf le_rfl le_sup_right

theorem joint (gs : ∀ a,g a ≠ l a) (d : count (L g ⊓ L l)=2)
    (hs : ∀ a,h a ≠ l a) (gh : ∀ a,g a ≠ h a) :
    ¬L g ⊓ L l ≤ L h := by
  obtain ⟨A,a,x⟩ := Axis51.jointFlag gs d
  obtain ⟨i,j,_,e⟩ := Finset.card_eq_two.mp a
  exact fun sub => hs i ((Axis51.forces gh (sub x) e).trans (Axis51.forces gs x.2 e).symm)

theorem pair (d : count (L g ⊓ L l)=2) (ne : ¬ L g ⊓ L l ≤ L h)
    (dim : count (L g ⊓ L h)=2) :
    3 ≤ count ((L g ⊓ L l) ⊔ (L g ⊓ L h)) := by
  have lt : count ((L g ⊓ L l) ⊓ (L g ⊓ L h)) < count (L g ⊓ L l) :=
    finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left (fun e => ne
      ((e.trans inf_le_right).trans inf_le_right)))
  have := Low51.mm (L g ⊓ L l) (L g ⊓ L h)
  omega

theorem price (d : count (L g ⊓ L l)=2) (ne : ¬L g ⊓ L l ≤ L h)
    (j : count (L g ⊓ L h)=2) (dg : count (H ⊓ L g)=4)
    (l1 : L g ⊓ L l ≤ H ⊓ L g) (l2 : L g ⊓ L h ≤ H ⊓ L g) : Fee (H ⊓ L g) 1 :=
  charge (fun E => ((L_gen E g).inf (L_gen E l)).sup ((L_gen E g).inf (L_gen E h)))
    (fun E => L_gen E g) (sup_le l1 l2) inf_le_right (pair d ne j) dg (dimL g)

theorem cycle (gs : ∀ a,g a≠l a) :
    count (L g ⊓ L l)=1 ∨ count (L g ⊓ L l)=2 := by
  have : count base=1 := base_dim
  have := F51.mono (le_inf (base_L g) (base_L l))
  have q : count (L g ⊓ L l) ≤ 2 := (P50Perm.disjoint_five _ _ gs).1
  omega

end
end Dual51
#print axioms Dual51.charge
#print axioms Dual51.forced
#print axioms Dual51.joint
#print axioms Dual51.pair
#print axioms Dual51.price
#print axioms Dual51.cycle

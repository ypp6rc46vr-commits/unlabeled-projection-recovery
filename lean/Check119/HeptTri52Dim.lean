import Check119.HeptTri52Base
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
namespace HeptTri52
open Hept52 P50 Module Submodule Algebra
noncomputable section
variable {A B C H D : Hept52.Sub}

theorem room (f : Frame A B C H) :
    count (A ⊓ (H ⊔ C)) + count (B ⊓ (H ⊔ C)) + 1 ≤ 10 + count (A ⊓ B ⊓ C) := by
  let T := H ⊔ C
  have eq : count T = 9 := by
    have q := mm H C
    rw [f.h,f.c,f.f] at q
    unfold T;omega
  have lo := Hept52.mono (show A ⊔ B ⊔ C ≤ (A ⊔ T) ⊔ (B ⊔ T) from
    sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans (le_sup_right.trans le_sup_left)))
  have hi := Hept52.mono (show T ≤ (A ⊔ T) ⊓ (B ⊔ T) from le_inf le_sup_right le_sup_right)
  have ma := mm A T
  have mb := mm B T
  have m := mm (A ⊔ T) (B ⊔ T)
  rw [f.a] at ma
  rw [f.b] at mb
  have := f.orth
  change count (A ⊓ T) + count (B ⊓ T) + 1 ≤ _
  omega

theorem block {U : Hept52.Sub} (q : count (H ⊓ A)=5) (u : U ≤ H ⊔ C) :
    count (A ⊓ U) - count ((H ⊓ A) ⊓ U) + 5 ≤ count (A ⊓ (H ⊔ C)) := by
  have le : (H ⊓ A) ⊔ (A ⊓ U) ≤ A ⊓ (H ⊔ C) :=
    sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left)) (inf_le_inf le_rfl u)
  have bound := Hept52.mono le
  have h := mm (H ⊓ A) (A ⊓ U)
  have v := Hept52.mono (show (H ⊓ A) ⊓ (A ⊓ U) ≤ (H ⊓ A) ⊓ U from inf_le_inf le_rfl inf_le_right)
  have := Hept52.mono (show H ⊓ A ≤ A ⊓ (H ⊔ C) from le_inf inf_le_right (inf_le_left.trans le_sup_left))
  omega

theorem cuts (f : Frame A B C H) (ord : count (A ⊓ (H ⊔ C)) ≤ count (B ⊓ (H ⊔ C)))
    {U D : Hept52.Sub} (ut : U ≤ H ⊔ C) (dt : D ≤ H ⊔ C) :
    let u := count ((H ⊓ B) ⊓ U)
    let z := count (B ⊓ U)
    let s := count ((H ⊓ A) ⊓ D)
    let w := count (A ⊓ D)
    z≤u+2 ∧ w≤s+1 ∧ (z-u)+(w-s)+1≤count (A ⊓ B ⊓ C) := by
  have a := block f.q dt
  have b := block f.r ut
  have := room f
  have := (Hept52.mono (show B ⊓ (H ⊔ C) ≤ B from inf_le_left)).trans_eq f.b
  have := (Hept52.mono (show A ⊓ B ⊓ C ≤ A ⊓ B from inf_le_left)).trans f.hi
  dsimp only
  omega

theorem budget_fit (f : Frame A B C H) (ord : count (A ⊓ (H ⊔ C)) ≤ count (B ⊓ (H ⊔ C)))
    {V : Hept52.Sub} (v13 : count V≤13)
    (cut : count V≤9 ∨ count ((H ⊓ A) ⊔ (H ⊓ B) ⊔ C)<9) :
    let Q := H ⊓ A
    let R := H ⊓ B
    let J := Q ⊓ R
    let P := Q ⊔ R
    let U := J ⊔ C
    let D := R ⊔ C
    0 + cost 1 (count J) (count (A ⊓ B)) +
      cost (count J) (count (R ⊓ U)) (count (B ⊓ U)) +
      cost (count (R ⊓ U)) (count R) (count B) +
      cost (count J) (count (Q ⊓ D)) (count (A ⊓ D)) +
      cost (count (Q ⊓ D)) (count Q) (count A) +
      cost (count P) (count H) (count V) ≤ price (count (A ⊓ B)) (count (A ⊓ B ⊓ C)) := by
  intro Q R J P U D
  have ph : P ≤ H := sup_le inf_le_left inf_le_left
  have ja : J ≤ A ⊓ B := inf_le_inf inf_le_right inf_le_right
  have ud : U ≤ D := sup_le_sup inf_le_right le_rfl
  have dt : D ≤ H ⊔ C := sup_le_sup inf_le_left le_rfl
  have q : count Q=5 := f.q
  have r : count R=5 := f.r
  have join : count P+count J=10 := (mm Q R).trans (by rw [q,r])
  have lo : 3≤count J := by have := (Hept52.mono ph).trans_eq f.h;omega
  have sub := Hept52.mono (show J ⊓ C ≤ A ⊓ B ⊓ C from inf_le_inf ja le_rfl)
  have first := mm J C
  change count U + count (J ⊓ C)=count J+count C at first
  have u0 := (show count C ≤ count U from Hept52.mono le_sup_right)
  have u1 := Hept52.mono ud
  have t := mm H C
  rw [f.h,f.c,f.f] at t
  have p9 : count (P ⊔ C) ≤ count (H ⊔ C) := Hept52.mono (sup_le_sup ph le_rfl)
  have ur : count D + count (R ⊓ U) = count R+count U := by
    have h := mm R U
    rwa [show R ⊔ U=D by unfold U D;rw [←sup_assoc,sup_eq_left.mpr (show J ≤ R from inf_le_right)]] at h
  have sd : count (P ⊔ C) + count (Q ⊓ D) = count Q+count D := by
    unfold P;rw [sup_assoc];exact mm Q D
  change count V≤9 ∨ count (P ⊔ C)<9 at cut
  rw [f.c] at first u0
  obtain ⟨az,bz,ab⟩ := cuts f ord (ud.trans dt) dt
  rw [q,r,f.a,f.b,f.h]
  refine budget lo (Hept52.mono ja) f.hi join
    (Hept52.mono (le_inf inf_le_right le_sup_left))
    ((Hept52.mono inf_le_left).trans_eq r)
    (Hept52.mono (le_inf inf_le_left (inf_le_right.trans le_sup_left)))
    ((Hept52.mono inf_le_left).trans_eq q)
    (by omega) (by omega) (Hept52.mono inf_le_left) az bz ab ?_ v13 (by omega)
  intro h
  have eq : C=U := eq_of_le_of_finrank_le le_sup_right (show count U≤count C by rw [f.c];omega)
  rw [←eq]
  exact f.bc

end
end HeptTri52
#print axioms HeptTri52.room
#print axioms HeptTri52.block
#print axioms HeptTri52.cuts
#print axioms HeptTri52.budget_fit

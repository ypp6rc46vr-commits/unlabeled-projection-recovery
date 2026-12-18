import Check119.Small51Base
namespace Small51
open P50 F51 Iso51 Module Submodule Algebra
noncomputable section
variable {A B D : Sub} {d : ℕ} {X Y : Side 4 d} {t : ℕ} {g h : Perm 4}

def Price (A : Sub) (t : ℕ) := ∃ E : FieldQ, Gen E A ∧ trdeg ℚ E ≤ (t:Cardinal)

theorem start (gb : ∀ E,Gen E B) : Price B 0 := by
  obtain ⟨E,z⟩ := Q122.rational_field
  exact ⟨E,gb E,z⟩

theorem raise (p : Price A t) (gen : ∀ E, Gen E A → Gen E B)
    (l : A ≤ D) (u : D ≤ B) :
    Price D (t+(count D-count A)*(count B-count D)) := by
  obtain ⟨E,a,z⟩ := p
  obtain ⟨F,_,w,f⟩ := a.grow (gen E a) l u z
  exact ⟨F,f,w⟩

theorem basic (X Y : Side 4 d) (g : Perm 4) :
    Price (Q X Y g) ((count (Q X Y g)-1)*(5-count (Q X Y g))) := by
  have p := raise (start base_gen) (fun E _ => L_gen E g) (bq X Y g) inf_le_right
  rw [show count base=1 from base_dim,show count (L g)=5 from dimL _,zero_add] at p
  exact p

theorem coarse (iso : M X Y ≤ perp (M X Y)) (Xr : count (M X Y)=5)
    (u : count (Q X Y g)=2) : Price (M X Y) 12 := by
  have p := raise (basic X Y g) (fun _ h => perp_gen h)
    (show Q X Y g ≤ M X Y from inf_le_left) (iso.trans (anti inf_le_left))
  have s : count (perp (Q X Y g))=8 := by have := perp_dim (Q X Y g);omega
  rw [Xr,s,u] at p;exact p

theorem paired (iso : M X Y ≤ perp (M X Y)) (a : count (Q X Y g)=3)
    (b : count (Q X Y h)+2=count (M X Y)) (e : count (L g ⊓ L h) ≤ 3) :
    Price (M X Y) (4+(count (M X Y)-3)*(5-count (M X Y))) ∨
    Price (Q X Y g) (count (L g ⊓ L h)) := by
  let D := Q X Y g
  let J := D ⊓ L h
  have sub : J ≤ L g ⊓ L h := inf_le_inf inf_le_right le_rfl
  have l : 1 ≤ count J := base_dim.ge.trans (mono (show base ≤ J from le_inf (bq X Y g) (base_L h)))
  have da : count D = 3 := a
  by_cases z : count J=1
  · left
    let Z := perp D ⊓ L h
    have small : count (D ⊔ L h)=7 := by
      have := Low51.mm D (L h)
      have : count (L h)=5 := dimL _
      unfold J at z;omega
    have dz : D ≤ perp D := (show D ≤ M X Y from inf_le_left).trans (iso.trans (anti inf_le_left))
    have u : count Z=3 := by
      have t := perp_dim (D ⊔ L h)
      rw [meet,perp_L,small] at t
      unfold Z;omega
    have eq : D ⊓ Z=J := by unfold Z J;rw [←inf_assoc,inf_eq_left.mpr dz]
    have k : count (D ⊔ Z)=5 := by have t := Low51.mm D Z;rw [eq] at t;omega
    have j : D ⊓ Q X Y h=J := by
      change D ⊓ (M X Y ⊓ L h) = _
      rw [←inf_assoc,inf_eq_left.mpr (show D ≤ M X Y from inf_le_left)]
    have sp : D ⊔ Q X Y h = M X Y := by
      apply eq_of_le_of_finrank_eq (show D ⊔ Q X Y h ≤ M X Y from sup_le inf_le_left inf_le_left)
      have q := Low51.mm D (Q X Y h)
      rw [j] at q
      change count _ = count _
      omega
    have m : M X Y ≤ D ⊔ Z := sp.ge.trans (sup_le_sup le_rfl
      (le_inf (inf_le_left.trans (iso.trans (anti inf_le_left))) inf_le_right))
    have p : Price D 4 := by have t := basic X Y g;rw [a] at t;exact t
    have w := raise p (fun E t => t.sup ((perp_gen t).inf (L_gen E h))) inf_le_left m
    rw [da,k] at w
    exact w
  right
  have p := raise (start base_gen) (fun E _ => (L_gen E g).inf (L_gen E h))
    (show base ≤ J from le_inf (bq X Y g) (base_L h)) sub
  have w := raise p (fun E _ => L_gen E g) (show J ≤ D from inf_le_left) inf_le_right
  rw [show count base=1 from base_dim,show count (L g)=5 from dimL _,da] at w
  obtain ⟨E,t,k⟩ := w
  refine ⟨E,t,k.trans (Nat.cast_le.mpr ?_)⟩
  have hi := mono sub
  have hi3 : count J ≤ 3 := hi.trans e
  interval_cases count J <;> omega
end
end Small51

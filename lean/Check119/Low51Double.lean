import Check119.Low51Orth
namespace Low51
open F51 P50 Module Submodule Algebra
set_option maxHeartbeats 1700000
variable {A B C H R D : Sub}
theorem mm (A B : Sub) : count (A ⊔ B)+count (A ⊓ B)=count A+count B :=
  finrank_sup_add_finrank_inf_eq A B

theorem fixed (ad : count A=5) (u : count R=4) (r : R ≤ A) (s : R ≤ H)
    (no : ¬ A ≤ H) : R = A ⊓ H := by
  have l : count (A ⊓ H) < count A :=
    finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left (fun e => no (e.trans inf_le_right)))
  apply eq_of_le_of_finrank_le (le_inf r s)
  change count _ ≤ count _
  omega

theorem full (ga : ∀ E, Gen E A) (gb : ∀ E, Gen E B) (gc : ∀ E,Gen E C)
    (ad : count A=5) (bd : count B=5) (cd : count C=5)
    (u : count R=4) (v : count D=4) (r : R ≤ A) (s : A ⊓ B ≤ R) (j : count (A ⊓ B)=2)
    (d : D ≤ B) (sum : R ⊔ D=H) (h : count (H ⊔ C)=8)
    (no : ¬B ≤ H ⊔ C) (le : A ≤ H ⊔ C) (ac : count (A ⊓ C) ≤ 2) :
    ∃ E : FieldQ, Gen E H ∧ trdeg ℚ E ≤ ((2:ℕ):Cardinal) := by
  have eq : A ⊔ C = H ⊔ C := eq_of_le_of_finrank_le (sup_le le le_sup_right)
    (show count (H ⊔ C) ≤ count (A ⊔ C) by have := mm A C;omega)
  have f := fixed bd v d ((le_sup_right.trans sum.le).trans le_sup_left) no
  obtain ⟨E,z⟩ := Q122.rational_field
  obtain ⟨F,_,t,g⟩ := ((ga E).inf (gb E)).grow (ga E) s r z
  refine ⟨F,?_,t.trans (Nat.cast_le.mpr ?_)⟩
  · rw [←eq] at f
    rw [←sum,f];exact g.sup ((gb F).inf ((ga F).sup (gc F)))
  unfold count at *
  rw [ad,u,j]

theorem double (ga : ∀ E, Gen E A) (gb : ∀ E, Gen E B) (gc : ∀ E,Gen E C)
    (ad : count A=5) (bd : count B=5) (cd : count C=5)
    (u : count R=4) (v : count D=4) (r : R ≤ A) (s : A ⊓ B ≤ R) (j : count (A ⊓ B)=2)
    (d : D ≤ B) (t : A ⊓ B ≤ D) (sum : R ⊔ D=H) (h : count (H ⊔ C)=8)
    (no : ¬C ≤ A ⊔ B) (x : ¬A ⊓ B ≤ C) (ac : count (A ⊓ C) ≤ 2) (bc : count (B ⊓ C) ≤ 2)
    (w : H ⊔ C ≤ W) :
    ∃ E : FieldQ, Gen E H ∧ trdeg ℚ E ≤ ((2:ℕ):Cardinal) := by
  have alt (a : A ≤ H ⊔ C) (b : B ≤ H ⊔ C) : False := by
    have e := eq_of_le_of_finrank_le (sup_le a b)
      (show count (H ⊔ C) ≤ count (A ⊔ B) by have := mm A B;omega)
    exact no (le_sup_right.trans e.ge)
  by_cases a : A ≤ H ⊔ C
  · exact full ga gb gc ad bd cd u v r s j d sum h (alt a) a ac
  by_cases b : B ≤ H ⊔ C
  · rw [inf_comm] at j t
    rw [sup_comm] at sum
    exact full gb ga gc bd ad cd v u d t j r sum h (fun a => alt a b) b bc
  have l : 6 ≤ count ((A ⊓ B) ⊔ C) := by
    have z : count ((A ⊓ B) ⊓ C) < count (A ⊓ B) :=
      finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left (fun f => x (f.trans inf_le_right)))
    have := mm (A ⊓ B) C
    omega
  have sh : R ≤ H ⊔ C := (le_sup_left.trans sum.le).trans le_sup_left
  have dh : D ≤ H ⊔ C := (le_sup_right.trans sum.le).trans le_sup_left
  obtain ⟨E,z⟩ := Q122.rational_field
  obtain ⟨F,_,p,g⟩ := (((ga E).inf (gb E)).sup (gc E)).grow (W_gen E)
    (sup_le (s.trans sh) le_sup_right) w z
  refine ⟨F,?_,p.trans (Nat.cast_le.mpr ?_)⟩
  · have gr : Gen F R := (fixed ad u r sh a).symm ▸ (ga F).inf g
    have gd : Gen F D := (fixed bd v d dh b).symm ▸ (gb F).inf g
    rw [←sum];exact gr.sup gd
  unfold count at *
  rw [h,W_dim];omega
end Low51

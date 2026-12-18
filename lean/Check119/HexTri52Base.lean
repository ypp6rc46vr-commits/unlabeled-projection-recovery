import Check119.Hex52Two
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace HexTri52
open P50 Hex52 Module Submodule Algebra
noncomputable section
variable {H A B C : Sub} {g h l : Perm 4} {t u : ℕ}

def Cert (H : Sub) := ∃ E : FieldQ,Gen E H ∧ trdeg ℚ E ≤ ((8:ℕ):Cardinal)

structure Frame (A B C H : Sub) : Prop where
  ag : ∀ E,Gen E A
  bg : ∀ E,Gen E B
  cg : ∀ E,Gen E C
  ba : base ≤ A
  bb : base ≤ B
  bh : base ≤ H
  hw : H ≤ W
  a : count A=6
  b : count B=6
  c : count C=6
  h : count H=6
  q : count (H ⊓ A)=4
  r : count (H ⊓ B)=4
  f : count (H ⊓ C)=4
  ab : count (A ⊓ B)=3
  ac : count (A ⊓ C)≤5
  bc : count (B ⊓ C)≤5

theorem swap (s : Frame A B C H) : Frame B A C H :=
  ⟨s.bg,s.ag,s.cg,s.bb,s.ba,s.bh,s.hw,s.b,s.a,s.c,s.h,s.r,s.q,s.f,
    by rw [inf_comm];exact s.ab,s.bc,s.ac⟩

theorem mm (A B : Sub) : count (A⊔B)+count (A⊓B)=count A+count B :=
  finrank_sup_add_finrank_inf_eq _ _

theorem step {E : FieldQ} (a : Gen E A) (c : Gen E C) (ab : A ≤ B) (bc : B ≤ C)
    (z : trdeg ℚ E ≤ (t:Cardinal)) :
    ∃ F : FieldQ, E≤F ∧ trdeg ℚ F ≤ ((t+cost (count A) (count B) (count C):ℕ):Cardinal) ∧
      Gen F B := a.grow c ab bc z

theorem budget {j p b d s z v : ℕ}
    (lo : 2≤j) (hi : j≤3) (join : p+j=8) (b6 : b≤6) (exp : b≤5 ∨ 7≤d)
    (low : j≤s) (top : s≤4) (small : z≤s+1) (v11 : v≤11)
    (space : d+4≤8+s) (cut : v≤8 ∨ d+4<8+s) :
    0 + cost 1 j 3 + cost j 4 b + cost j s z + cost s 4 6 + cost p 6 v ≤ 8 := by
  rw [show p=8-j by omega]
  interval_cases j <;> interval_cases s <;> unfold cost <;> omega

theorem first (f : Frame A B C H) :
    ∃ U : Sub, (∀ E,Gen E U) ∧ H ⊓ B ≤ U ∧ count U ≤ 6 ∧
      (count U ≤ 5 ∨ 7 ≤ count ((H ⊓ B) ⊔ C)) := by
  by_cases e : H ⊓ B ≤ C
  · exact ⟨B ⊓ C,fun E => (f.bg E).inf (f.cg E),le_inf inf_le_right e,
      f.bc.trans (by decide),.inl f.bc⟩
  have lt : C < (H ⊓ B) ⊔ C := lt_of_le_not_ge le_sup_right (fun u => e (le_sup_left.trans u))
  have h : count C < count ((H ⊓ B) ⊔ C) := finrank_lt_finrank_of_lt lt
  rw [f.c] at h
  exact ⟨B,f.bg,inf_le_right,f.b.le,.inr h⟩

theorem last {P : Sub} (f : Frame A B C H) {E : FieldQ} (g : Gen E P) (ph : P ≤ H) :
    ∃ V : Sub, Gen E V ∧ H ≤ V ∧ count V ≤ 11 ∧ (count V ≤ 8 ∨ count (P ⊔ C)<8) := by
  have w := mm H C
  rw [f.h,f.c,f.f] at w
  by_cases small : count (P ⊔ C)<8
  · exact ⟨W,W_gen E,f.hw,(show count W=11 from W_dim).le,.inr small⟩
  have eq : P ⊔ C = H ⊔ C := eq_of_le_of_finrank_le (sup_le_sup ph le_rfl)
    (show count (H ⊔ C) ≤ count (P ⊔ C) by omega)
  rw [←eq] at w
  exact ⟨P ⊔ C,g.sup (f.cg E),le_sup_left.trans eq.ge,by omega,.inl (by omega)⟩

end
end HexTri52
#print axioms HexTri52.swap
#print axioms HexTri52.mm
#print axioms HexTri52.step
#print axioms HexTri52.budget
#print axioms HexTri52.first
#print axioms HexTri52.last

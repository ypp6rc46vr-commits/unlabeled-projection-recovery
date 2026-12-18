import Check119.Hept52Two
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
namespace HeptTri52
open Hept52 P50 Module Submodule Algebra
noncomputable section
variable {A B C H D : Hept52.Sub}

def price (e n : ℕ) : ℕ := if e=3 ∨ n≤2 then 6 else 9
def Cert (H : Hept52.Sub) (k : ℕ) := ∃ E : FieldQ, Gen E H ∧ trdeg ℚ E ≤ (k:Cardinal)

structure Frame (A B C H : Hept52.Sub) : Prop where
  ag : ∀ E,Gen E A
  bg : ∀ E,Gen E B
  cg : ∀ E,Gen E C
  ba : base ≤ A
  bb : base ≤ B
  bh : base ≤ H
  hw : H ≤ W
  a : count A=7
  b : count B=7
  c : count C=7
  h : count H=7
  q : count (H ⊓ A)=5
  r : count (H ⊓ B)=5
  f : count (H ⊓ C)=5
  lo : 3 ≤ count (A ⊓ B)
  hi : count (A ⊓ B) ≤ 4
  orth : count (A ⊔ B ⊔ C) + count (A ⊓ B ⊓ C)=14
  ac : count (A ⊓ C)≤6
  bc : count (B ⊓ C)≤6

theorem swap (f : Frame A B C H) : Frame B A C H :=
  ⟨f.bg,f.ag,f.cg,f.bb,f.ba,f.bh,f.hw,f.b,f.a,f.c,f.h,f.r,f.q,f.f,
    by rw [inf_comm];exact f.lo,by rw [inf_comm];exact f.hi,
    by rw [sup_comm B A,inf_comm B A];exact f.orth,f.bc,f.ac⟩

theorem mm (A B : Hept52.Sub) : count (A⊔B)+count (A⊓B)=count A+count B :=
  finrank_sup_add_finrank_inf_eq _ _

theorem step {E : FieldQ} {t : ℕ} (a : Gen E A) (c : Gen E C) (ab : A ≤ B) (bc : B ≤ C)
    (z : trdeg ℚ E ≤ (t:Cardinal)) :
    ∃ F : FieldQ, E≤F ∧ trdeg ℚ F ≤ ((t+cost (count A) (count B) (count C):ℕ):Cardinal) ∧
      Gen F B := a.grow c ab bc z

theorem budget {j p e n u z s w v : ℕ} (lo : 3≤j) (hi : j≤e) (e4 : e≤4)
    (join : p+j=10) (b1 : j≤u) (b2 : u≤5) (a1 : j≤s) (a2 : s≤5)
    (f : u+s≥8) (g : u+s+n≥8+j) (ne : n≤e)
    (first : z≤u+2) (last : w≤s+1) (both : (z-u)+(w-s)+1≤n)
    (short : s≤3 ∨ (s≤4 ∧ 9<v) → z≤6)
    (v13 : v≤13) (cut : v≤9 ∨ (u+s≥9 ∧ u+s+n≥9+j)) :
    0 + cost 1 j e + cost j u z + cost u 5 7 + cost j s w + cost s 5 7 + cost p 7 v ≤ price e n := by
  rw [show p=10-j by omega]
  have j4 : j≤4 := by omega
  interval_cases j <;> interval_cases u <;> interval_cases s <;> unfold cost price <;> split <;> omega

theorem last {P : Hept52.Sub} (f : Frame A B C H) {E : FieldQ} (g : Gen E P) (ph : P ≤ H) :
    ∃ V : Hept52.Sub, Gen E V ∧ H ≤ V ∧ count V ≤ 13 ∧ (count V ≤ 9 ∨ count (P ⊔ C)<9) := by
  have w := mm H C
  rw [f.h,f.c,f.f] at w
  by_cases small : count (P ⊔ C)<9
  · exact ⟨W,W_gen E,f.hw,(show count W=13 from W_dim).le,.inr small⟩
  have eq : P ⊔ C = H ⊔ C := eq_of_le_of_finrank_le (sup_le_sup ph le_rfl)
    (show count (H ⊔ C) ≤ count (P ⊔ C) by omega)
  rw [←eq] at w
  exact ⟨P ⊔ C,g.sup (f.cg E),le_sup_left.trans eq.ge,by omega,.inl (by omega)⟩

end
end HeptTri52
#print axioms HeptTri52.swap
#print axioms HeptTri52.mm
#print axioms HeptTri52.step
#print axioms HeptTri52.budget
#print axioms HeptTri52.last

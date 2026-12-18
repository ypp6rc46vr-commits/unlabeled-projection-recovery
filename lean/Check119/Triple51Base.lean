import Check119.F51Two
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Triple51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B C H : Sub}

def Cert (H : Sub) := ∃ E : FieldQ, Gen E H ∧ trdeg ℚ E ≤ (6 : Cardinal)

structure Frame (A B C H : Sub) : Prop where
  ag : ∀ E,Gen E A
  bg : ∀ E,Gen E B
  cg : ∀ E,Gen E C
  ba : base ≤ A
  bb : base ≤ B
  bc : base ≤ C
  bh : base ≤ H
  hw : H ≤ W
  a5 : count A = 5
  b5 : count B = 5
  c5 : count C = 5
  h5 : count H = 5
  qa : count (H ⊓ A) = 3
  qb : count (H ⊓ B) = 3
  qc : count (H ⊓ C) = 3

theorem swap (s : Frame A B C H) : Frame B A C H :=
  ⟨s.bg,s.ag,s.cg,s.bb,s.ba,s.bc,s.bh,s.hw,s.b5,s.a5,s.c5,s.h5,s.qb,s.qa,s.qc⟩

theorem permute (s : Frame A B C H) : Frame A C B H :=
  ⟨s.ag,s.cg,s.bg,s.ba,s.bc,s.bb,s.bh,s.hw,s.a5,s.c5,s.b5,s.h5,s.qa,s.qc,s.qb⟩

theorem dim_add (A B : Sub) : count (A⊔B) + count (A⊓B) = count A + count B :=
  finrank_sup_add_finrank_inf_eq _ _

theorem choose_step {E : FieldQ} {t : ℕ} (a : Gen E A) (c : Gen E C)
    (ab : A ≤ B) (bc : B ≤ C) (cost0 : trdeg ℚ E ≤ (t:Cardinal)) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤
      ((t + cost (count A) (count B) (count C) : ℕ) : Cardinal) ∧ Gen F B :=
  a.grow c ab bc cost0

theorem finish {E : FieldQ} {t : ℕ} (g : Gen E H) (h : trdeg ℚ E ≤ (t:Cardinal))
    (le : t ≤ 6) : Cert H := by
  exact ⟨E,g,h.trans (by exact_mod_cast le)⟩

theorem base_count : count base = 1 := base_dim

theorem combine {E : FieldQ} {t : ℕ} (g : Gen E A) (h : trdeg ℚ E ≤ (t:Cardinal))
    (le : t≤2) (ah : A≤H) (hw : H≤W) (four : count A=4) (five : count H=5) : Cert H := by
  obtain ⟨F,_,cap,e⟩ := choose_step g (W_gen E) ah hw h
  apply finish e cap
  rw [four,five,show count W=9 from W_dim]
  unfold cost
  omega

theorem rational_meet {Q R : Sub} (a : ∀ E, Gen E A) (b : ∀ E, Gen E B)
    (qa : Q ≤ A) (rb : R ≤ B) (eq : count (Q⊓R)=count (A⊓B)) (E : FieldQ) :
    Gen E (Q⊓R) := by
  rw [eq_of_le_of_finrank_eq (inf_le_inf qa rb) eq]
  exact (a E).inf (b E)

end
end Triple51
#print axioms Triple51.swap
#print axioms Triple51.permute
#print axioms Triple51.dim_add
#print axioms Triple51.choose_step
#print axioms Triple51.finish
#print axioms Triple51.base_count
#print axioms Triple51.combine
#print axioms Triple51.rational_meet

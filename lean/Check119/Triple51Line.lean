import Check119.Triple51Direct
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Triple51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B C H : Sub}

theorem joined {Q R : Sub}
    (pg : ∀ E, Gen E (Q⊓R)) (bc : ∀ E, Gen E B)
    (qh : Q≤H) (rh : R≤H) (rb : R≤B) (hw : H≤W)
    (pivot : ∀ E,Gen E R → Gen E Q)
    (two : count (Q⊓R)=2) (q3 : count Q=3) (r3 : count R=3)
    (h5 : count H=5) (b5 : count B=5) : Cert H := by
  obtain ⟨E,hE⟩ := Q122.rational_field
  obtain ⟨F,_,n,g⟩ := choose_step (pg E) (bc E) (show Q⊓R≤R from inf_le_right) rb hE
  have eq : count (Q⊔R)=4 := by have := dim_add Q R;omega
  apply combine ((pivot F g).sup g) n _ (sup_le qh rh) hw eq h5
  rw [two,r3,b5]
  decide

theorem spanning (s : Frame A B C H)
    (ab : count (A⊓B)=2) (ac : count (A⊓C)=2)
    (qr : count ((H⊓A)⊓(H⊓B))=2) (qt : count ((H⊓A)⊓(H⊓C))=2)
    (span : (H⊓A)⊔(H⊓B)⊔(H⊓C)=H) : Cert H := by
  let Q := H⊓A
  let R := H⊓B
  let T := H⊓C
  have pg : ∀ E, Gen E (Q⊓R) := rational_meet s.ag s.bg inf_le_right inf_le_right
    (qr.trans ab.symm)
  have mg : ∀ E, Gen E (Q⊓T) := rational_meet s.ag s.cg inf_le_right inf_le_right
    (qt.trans ac.symm)
  obtain ⟨E,hE⟩ := Q122.rational_field
  obtain ⟨E₁,_,t₁,g₁⟩ := choose_step (pg E) (s.ag E) (show Q⊓R≤Q from inf_le_left)
    inf_le_right hE
  obtain ⟨E₂,l₂,t₂,g₂⟩ := choose_step (pg E₁) (s.bg E₁) (show Q⊓R≤R from inf_le_right)
    inf_le_right t₁
  obtain ⟨E₃,l₃,t₃,g₃⟩ := choose_step (mg E₂) (s.cg E₂) (show Q⊓T≤T from inf_le_right)
    inf_le_right t₂
  have gen := ((g₁.mono (l₂.trans l₃)).sup (g₂.mono l₃)).sup g₃
  change Q⊔R⊔T=H at span
  rw [span] at gen
  apply finish gen t₃
  unfold Q R T
  rw [qr,qt,s.qa,s.qb,s.qc,s.a5,s.b5,s.c5]
  decide

theorem line (s : Frame A B C H)
    (ab : count (A⊓B)=2) (ac : count (A⊓C)=2) (bc : count (B⊓C)≤3)
    (qr : count ((H⊓A)⊓(H⊓B))=2) (qt : count ((H⊓A)⊓(H⊓C))=2) : Cert H := by
  let Q := H⊓A
  let R := H⊓B
  let T := H⊓C
  have q3 : count Q=3 := s.qa
  have r3 : count R=3 := s.qb
  have t3 : count T=3 := s.qc
  have h5 := s.h5
  have qa : Q≤A := inf_le_right
  have rb : R≤B := inf_le_right
  have tc : T≤C := inf_le_right
  have pg : ∀ E, Gen E (Q⊓R) := rational_meet s.ag s.bg qa rb (qr.trans ab.symm)
  have mg : ∀ E, Gen E (Q⊓T) := rational_meet s.ag s.cg qa tc (qt.trans ac.symm)
  change count (Q⊓R)=2 at qr
  change count (Q⊓T)=2 at qt
  have eq : R⊓T=R⊓C := by
    unfold R T
    rw [←inf_assoc,inf_eq_left.mpr (show H⊓B≤H from inf_le_left)]
  by_cases high : 3 ≤ count (R⊓C)
  · have p : R = B⊓C := by
      have h : R≤C := inf_eq_left.mp (eq_of_le_of_finrank_le
        (show R⊓C≤R from inf_le_left) (r3.le.trans high))
      exact eq_of_le_of_finrank_le (le_inf rb h) (bc.trans_eq r3.symm)
    apply joined (Q:=R) (R:=Q) _ s.ag inf_le_left inf_le_left qa s.hw _
      (by rw [inf_comm,qr]) r3 q3 h5 s.a5
    · rw [inf_comm];exact pg
    intro E _
    rw [p]
    exact (s.bg E).inf (s.cg E)
  by_cases whole : Q⊔R⊔T=H
  · exact spanning s ab ac qr qt whole
  apply joined pg s.bg inf_le_left inf_le_left rb s.hw _ qr q3 r3 h5 s.b5
  intro E rg
  by_cases low : count (R⊓C)<2
  · have h : ((Q⊓R)⊔(Q⊓T))=Q := by
      apply eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
      have u := dim_add (Q⊓R) (Q⊓T)
      have v : count ((Q⊓R)⊓(Q⊓T)) ≤ count (R⊓C) :=
        F51.mono (inf_le_inf inf_le_right (inf_le_right.trans tc))
      change count Q ≤ count ((Q⊓R)⊔(Q⊓T))
      omega
    exact h ▸ (pg E).sup (mg E)
  have proper : count (Q⊔R⊔T)<5 := by
    by_contra! z
    exact whole (eq_of_le_of_finrank_le
      (sup_le (sup_le inf_le_left inf_le_left) inf_le_left) (h5.le.trans z))
  have four : count (R⊔T)=4 := by
    have t := dim_add R T
    rw [eq] at t
    omega
  rw [sup_assoc] at proper
  have incl : Q⊔(R⊔T) = R⊔T := (eq_of_le_of_finrank_le le_sup_right
    (show count (Q⊔(R⊔T)) ≤ count (R⊔T) by omega)).symm
  have qrc : Q≤R⊔C := (sup_eq_right.mp incl).trans (sup_le_sup_left tc R)
  have z := (cut_bound s rb r3).1
  have fixed : Q=A⊓(R⊔C) := eq_of_le_of_finrank_le (le_inf qa qrc)
    (show count (A⊓(R⊔C)) ≤ count Q by omega)
  rw [fixed]
  exact (s.ag E).inf (rg.sup (s.cg E))

end
end Triple51
#print axioms Triple51.joined
#print axioms Triple51.spanning
#print axioms Triple51.line

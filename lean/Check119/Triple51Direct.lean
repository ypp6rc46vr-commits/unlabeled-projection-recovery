import Check119.Triple51Base
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Triple51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B C H : Sub}

theorem fee_direct {d m n s t z : ℕ}
    (range : (d=1 ∧ m≤n ∧ n≤4) ∨ (d=2 ∧ m=2 ∧ n≤3))
    (lo : 1≤t) (hi : t≤3) (eq : s+t=4) (p : z+t≤3+m) (q : z+n≤5+d) :
    0 + cost 1 t n + cost t 3 5 + cost 1 s z + cost s 3 5 ≤ 6 := by
  interval_cases t
  · rw [show s=3 by omega];unfold cost;omega
  · rw [show s=2 by omega];unfold cost;omega
  · rw [show s=1 by omega];unfold cost;omega

theorem cut_bound {R : Sub} (s : Frame A B C H) (rb : R ≤ B) (three : count R=3) :
    let Z := A ⊓ (R⊔C)
    count Z + count (R⊓C) ≤ 3 + count (A⊓C) ∧
      count Z + count (B⊓C) ≤ 5 + count (A⊓B) := by
  intro Z
  have az : Z≤A := inf_le_left
  have zc : Z≤R⊔C := inf_le_right
  have e1 : count (Z⊔C) ≤ count (R⊔C) := F51.mono (sup_le zc le_sup_right)
  have e2 : count (Z⊓C) ≤ count (A⊓C) := F51.mono (inf_le_inf_right _ az)
  have e3 : count (Z⊔B) ≤ count (B⊔C) :=
    F51.mono (sup_le (zc.trans (sup_le_sup_right rb _)) le_sup_left)
  have e4 : count (Z⊓B) ≤ count (A⊓B) := F51.mono (inf_le_inf_right _ az)
  have a := dim_add Z C
  have b := dim_add Z B
  have c := dim_add R C
  have d := dim_add B C
  have := s.c5
  have := s.b5
  omega

theorem direct (s : Frame A B C H)
    (range : (count (A⊓B)=1 ∧ count (A⊓C)≤count (B⊓C) ∧ count (B⊓C)≤4) ∨
      (count (A⊓B)=2 ∧ count (A⊓C)=2 ∧ count (B⊓C)≤3))
    (dis : count ((H⊓A) ⊓ (H⊓B))=1) : Cert H := by
  let Q := H⊓A
  let R := H⊓B
  let Z := A ⊓ (R⊔C)
  let S := Q ⊓ (R⊔C)
  have qa : Q≤A := inf_le_right
  have rb : R≤B := inf_le_right
  have q3 : count Q=3 := s.qa
  have r3 : count R=3 := s.qb
  have join : Q⊔R=H := by
    apply eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
    change count (Q⊔R) = count H
    have e := dim_add Q R
    change count (Q⊓R) = 1 at dis
    have := s.h5
    omega
  have bs : base ≤ S := le_inf (le_inf s.bh s.ba) (le_sup_of_le_right s.bc)
  have br : base ≤ R⊓C := le_inf (le_inf s.bh s.bb) s.bc
  have eq : count S + count (R⊓C) = 4 := by
    have a := dim_add Q (R⊔C)
    rw [←sup_assoc,join] at a
    have b := dim_add H C
    have c := dim_add R C
    have := s.qc
    have := s.h5
    unfold S
    omega
  obtain ⟨E,hE⟩ := Q122.rational_field
  obtain ⟨E₁,_,t₁,g₁⟩ := choose_step (base_gen E) ((s.bg E).inf (s.cg E)) br
    (inf_le_inf_right C rb) hE
  obtain ⟨E₂,_,t₂,g₂⟩ := choose_step g₁ (s.bg E₁) (show R⊓C≤R from inf_le_left) rb t₁
  have gz : Gen E₂ Z := (s.ag E₂).inf (g₂.sup (s.cg E₂))
  obtain ⟨E₃,l₃,t₃,g₃⟩ := choose_step (base_gen E₂) gz bs
    (show S≤Z from inf_le_inf_right (R⊔C) qa) t₂
  obtain ⟨E₄,l₄,t₄,g₄⟩ := choose_step g₃ (s.ag E₃) (show S≤Q from inf_le_left) qa t₃
  apply finish (show Gen E₄ H from join ▸ g₄.sup (g₂.mono (l₃.trans l₄))) t₄
  rw [base_count,q3,r3,s.a5,s.b5]
  obtain ⟨p,q⟩ := cut_bound s rb r3
  exact fee_direct range (base_count.ge.trans (F51.mono br))
    ((F51.mono (show R⊓C≤R from inf_le_left)).trans_eq r3) eq p q

end
end Triple51
#print axioms Triple51.fee_direct
#print axioms Triple51.cut_bound
#print axioms Triple51.direct

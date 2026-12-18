import Check119.Lower53Swap
set_option maxHeartbeats 1200000
namespace Rainbow53
open Finset Equiv
variable {D : ℕ} [NeZero D] {h : Finset (J D) → ℝ}

noncomputable def score (h : Finset (J D) → ℝ) (a b : C) (p : P D) := if h (block p a)=h (block p b) then 1 else 0
noncomputable def pool (h : Finset (J D) → ℝ) (a b c : C) (p : P D) :=
  ∑ t : Option (Fin D),score h a b (turn b c t p)
noncomputable def total (h : Finset (J D) → ℝ) (a b : C) := ∑ p,score h a b p

theorem charge (pr : Proper h) {a b c : C} (ab : a≠b) (ac : a≠c) (bc : b≠c) (p : P D) :
    pool h a b c p ≤ 1 := by
  unfold pool score
  simp only [fixed p b c a _ ab ac,sum_boole]
  apply card_le_one.mpr
  intro u hu v hv
  exact varying pr p bc ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)

theorem average (a b c : C) (h : Finset (J D) → ℝ) :
    ∑ p,pool h a b c p = (D+1)*total h a b := by
  unfold pool
  rw [sum_comm]
  have eq (t : Option (Fin D)) : ∑ p,score h a b (turn b c t p) = total h a b :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (b,0) (slot b c t))) _ _ (fun _ => rfl)
  simp only [eq,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul]

theorem bound (pr : Proper h) {a b c : C} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (D+1)*total h a b ≤ Fintype.card (P D) := by
  rw [←average a b c]
  simpa using sum_le_sum (s:=univ) (fun p _ => charge pr ab ac bc p)

theorem full (pr : Proper h) {a b c : C} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (exactly : (D+1)*total h a b = Fintype.card (P D)) (p : P D) :
    pool h a b c p=1 := by
  by_contra ne
  have u : ∑ p,pool h a b c p < ∑ _ : P D,(1:ℕ) :=
    sum_lt_sum (fun j _ => charge pr ab ac bc j) ⟨p,mem_univ _, lt_of_le_of_ne (charge pr ab ac bc p) ne⟩
  rw [average,exactly] at u
  simp at u

theorem rainbow (pr : Proper h) : ∃ p : P D,Function.Injective (fun a => h (block p a)) := by
  by_contra! no
  have one (p : P D) : 1 ≤ score h 0 1 p + score h 0 2 p + score h 1 2 p := by
    by_contra! none
    apply no p
    intro x y eq
    unfold score at none
    fin_cases x <;> fin_cases y <;> simp_all
  have pos : 0 < Fintype.card (P D) := Fintype.card_pos
  have all : Fintype.card (P D) ≤ total h 0 1 + total h 0 2 + total h 1 2 := by
    simpa [sum_add_distrib,total] using sum_le_sum (s:=univ) (fun p _ => one p)
  have k01 := bound pr (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
  have k02 := bound pr (a:=0) (b:=2) (c:=1) (by decide) (by decide) (by decide)
  have k12 := bound pr (a:=1) (b:=2) (c:=0) (by decide) (by decide) (by decide)
  have lo : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  by_cases u : D=1
  · apply no 1
    intro i j e
    by_contra ne
    exact pr _ _ (size 1 i) (size 1 j) (by omega)
      ⟨(1:P D) (i,0),(inside _ _ _ _).mpr rfl,by rw [inside];exact ne⟩ e
  have di : D=2 := by
    by_contra! t
    have := Nat.mul_le_mul_left (D+1) all
    have := Nat.mul_le_mul_right (Fintype.card (P D)) (show 4 ≤ D+1 by omega)
    simp only [mul_add] at *
    omega
  have s := Nat.mul_le_mul_left (D+1) all
  rw [mul_add,mul_add] at s
  have x : (D+1)*total h 0 1=Fintype.card (P D) := by nlinarith
  have y : (D+1)*total h 0 2=Fintype.card (P D) := by nlinarith
  obtain ⟨p,hp⟩ : ∃ p,h (block p 0)=h (block p 2) := by
    by_contra! bad
    simp [total,score,bad] at y
    omega
  have f := full pr (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide) x p
  have eq : h (block p 0)=h (block p 1) := by
    by_contra ne
    have z (t : Option (Fin D)) : score h 0 1 (turn 1 2 t p)=0 := by
      unfold score
      rw [fixed _ _ _ _ _ (by decide) (by decide),if_neg]
      cases t with
      | none => simpa [turn,slot] using ne
      | some i => rw [hp];exact (cross pr p (b:=1) (c:=2) (by decide) di i).symm
    simp [pool,z] at f
  have lt : Fintype.card (P D) < total h 0 1 + total h 0 2 + total h 1 2 := by
    have t := sum_lt_sum (s:=univ) (fun p _ => one p) ⟨p,mem_univ _,by simp [score,eq,eq.symm.trans hp]⟩
    simpa [sum_add_distrib,total] using t
  nlinarith
end Rainbow53

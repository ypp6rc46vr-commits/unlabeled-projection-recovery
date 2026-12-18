import Check119.Seven53Transfer
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
namespace Seven53
open P50 Module Submodule Set Algebra
noncomputable section
variable {E F : FieldQ} {A B C : Sub} {t : ℕ}

def count (A : Sub) := finrank ℝ A
def cost (a b c : ℕ) := (b-a)*(c-b)
def dual {d : ℕ} (X Y : Side 6 d) (g : Perm 6) : Sub := K X Y ⊓ L g
def fee (r a b e j : ℕ) :=
  cost 1 j e + cost j a 7 + cost j b 7 + cost (a+b-j) (13-r) 13

theorem two (A B H : Sub) (k : Sub) (ab : base ≤ A ⊓ B)
    (a : A ≤ k) (b : B ≤ k) (top : k ≤ W)
    (g h : Perm 6) (ag : A ≤ L g) (bh : B ≤ L h)
    (hs : H = A ⊓ B) (r : ℕ) (rk : count k + r = 13) :
    ∃ F : FieldQ,Gen F k ∧ trdeg ℚ F ≤
      (fee r (count A) (count B) (count (L g ⊓ L h)) (count H) : Cardinal) := by
  subst H
  obtain ⟨E,hE⟩ := Q122.rational_field
  obtain ⟨E₁,_,t₁,j₁⟩ := (base_gen E).grow ((L_gen E g).inf (L_gen E h)) ab (inf_le_inf ag bh) hE
  obtain ⟨E₂,f₂,t₂,j₂⟩ := j₁.grow (L_gen E₁ g) inf_le_left ag t₁
  obtain ⟨E₃,f₃,t₃,j₃⟩ := (j₁.mono f₂).grow (L_gen E₂ h) inf_le_right bh t₂
  obtain ⟨F,_,le,u⟩ := ((j₂.mono f₃).sup j₃).grow (W_gen E₃) (sup_le a b) top t₃
  refine ⟨F,u,?_⟩
  have q := A.finrank_sup_add_finrank_inf_eq B
  have q' : count (A ⊔ B) = count A + count B-count (A ⊓ B) := by unfold count; omega
  have s : count k = 13-r := by omega
  unfold fee cost
  rw [←q',←s]
  rw [base_dim,zero_add,dimL,dimL,W_dim] at le
  exact le

variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}

theorem count_dual (X Y : Side 6 d) (g : Perm 6) :
    rank X Y g + count (dual X Y g)=7 := intersect _ _ _

theorem mono {A B : Sub} (le : A ≤ B) : count A ≤ count B := finrank_mono le
set_option maxHeartbeats 3000000 in
theorem two_bound (c : Case v X Y σ) (g h : Perm 6) :
    let A := dual X Y g
    let B := dual X Y h
    let j := count (A ⊓ B)
    let e := count (L g ⊓ L h)
    1 ≤ j ∧ j ≤ e ∧ j ≤ count A ∧ j ≤ count B ∧ count A+count B+dim X Y ≤ 13+j ∧
      (∑ i,rank X Y (σ i)) < d*dim X Y + fee (dim X Y) (count A) (count B) e j := by
  intro A B j e
  have ab : base ≤ A ⊓ B := le_inf (le_inf (base_K c.cx c.cy) (base_L _))
    (le_inf (base_K c.cx c.cy) (base_L _))
  have a : A ≤ K X Y := inf_le_left
  have b : B ≤ K X Y := inf_le_left
  have g' : A ≤ L g := inf_le_right
  have h' : B ≤ L h := inf_le_right
  have rk : count (K X Y) + dim X Y = 13 := by rw [add_comm];exact dimK X Y c.cx
  obtain ⟨F,u,q⟩ := two A B (A ⊓ B) (K X Y) ab a b inf_le_right g h g' h' rfl (dim X Y) rk
  refine ⟨base_dim.ge.trans (mono ab),mono (inf_le_inf g' h'),
    mono inf_le_left,mono inf_le_right,?_,transfer (t:=fee (dim X Y) (count A) (count B) e j) c u q⟩
  have le : count (A ⊔ B) ≤ count (K X Y) := mono (sup_le a b)
  have z : count (A ⊔ B)+j=count A+count B := A.finrank_sup_add_finrank_inf_eq B
  omega
end
end Seven53

import Check119.F51Four
namespace F51
open P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem base_dual (c : Case v X Y σ) (g : Perm 4) : base ≤ dual X Y g :=
  le_inf (base_K c.cx c.cy) (base_L g)
theorem axis_gen (c : Case v X Y σ) (r : dim X Y=4)
    {g : Perm 4} (a : rank X Y g=1) (E : FieldQ) (i : I)
    (h : rank X Y (σ i)=2 ∧ ¬line X Y g ≤ line X Y (σ i)) :
    Gen E (dual X Y g ⊓ dual X Y (σ i)) ∧ count (dual X Y g ⊓ dual X Y (σ i))=2 := by
  obtain ⟨j,e,_⟩ := axis_pair c a h.2 (.inr ⟨r,h.1⟩)
  have sub : dual X Y g ⊓ dual X Y (σ i) ≤ L g ⊓ L (σ i) :=
    inf_le_inf (show dual X Y g ≤ L g from inf_le_right) (show dual X Y (σ i) ≤ L (σ i) from inf_le_right)
  exact ⟨(eq_of_le_of_finrank_eq sub (j.trans e.symm)).symm ▸ (L_gen E g).inf (L_gen E _),j⟩

theorem four_axis (c : Case v X Y σ) (r : dim X Y=4)
    {g : Perm 4} (a : rank X Y g=1) : False := by
  obtain ⟨S,big,m⟩ := away c r a
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
  let A := dual X Y g
  let B i := dual X Y (σ i)
  let J i := A ⊓ B i
  obtain ⟨E,zero⟩ := Q122.rational_field
  obtain ⟨gi,di⟩ := axis_gen c r a E i (m i hi)
  obtain ⟨j,hj,no⟩ : ∃ j ∈ S, ¬ J i ≤ J j := by
    by_contra! p
    exact big.not_ge (thin c S (J i) di.ge (fun j hj => le_trans (p j hj) (inf_le_right.trans inf_le_right)))
  obtain ⟨gj,dj⟩ := axis_gen c r a E j (m j hj)
  have l : 3 ≤ count (J i ⊔ J j) := by
    have t : J j < J i ⊔ J j := lt_of_le_not_ge le_sup_right (fun e => no (le_sup_left.trans e))
    exact lt_of_eq_of_lt dj.symm (finrank_lt_finrank_of_lt t)
  have f : count A = 4 := by have := count_dual X Y g;unfold A;omega
  have b : count (B i)=3 := by have := count_dual X Y (σ i);have := (m i hi).1;unfold B;omega
  have k : count (K X Y)=5 := by have : dim X Y + count (K X Y)=9 := dimK X Y c.cx;omega
  have sa : J i ⊔ J j ≤ A := sup_le inf_le_left inf_le_left
  obtain ⟨E₁,inc,price₁,ga⟩ := (gi.sup gj).grow (L_gen E g) sa
    (show A ≤ L g from inf_le_right) zero
  have le₁ : Algebra.trdeg ℚ E₁ ≤ ((1:ℕ):Cardinal) := by
    refine price₁.trans (Nat.cast_le.mpr ?_)
    change 0+(count A-count (J i ⊔ J j))*(count (L g)-count A)≤1
    rw [f,show count (L g)=5 from dimL g]
    omega
  obtain ⟨E₂,inc₂,price₂,gb⟩ := (gi.mono inc).grow (L_gen E₁ (σ i))
    (show J i ≤ B i from inf_le_right) (show B i ≤ L (σ i) from inf_le_right) le₁
  have le₂ : Algebra.trdeg ℚ E₂ ≤ ((3:ℕ):Cardinal) := by
    refine price₂.trans (Nat.cast_le.mpr ?_)
    change 1+(count (B i)-count (J i))*(count (L (σ i))-count (B i))≤3
    rw [b,show count (L (σ i))=5 from dimL _,show count (J i)=2 from di]
  have sup : A ⊔ B i = K X Y := by
    have t : count (A ⊔ B i)+count (J i) = count A + count (B i) := A.finrank_sup_add_finrank_inf_eq _
    apply eq_of_le_of_finrank_eq (show A ⊔ B i ≤ K X Y from sup_le inf_le_left inf_le_left)
    change count (A ⊔ B i)=count (K X Y)
    have : count (J i)=2 := di
    omega
  have u := transfer c (show Gen E₂ (K X Y) from sup ▸ (ga.mono inc₂).sup gb) le₂
  rw [r] at u
  have hd := c.hd
  have m' := c.m
  have p := Q122.cost_lb (fun j => rank X Y (σ j)) 1 (fun _ => c.pos _)
  have t := rows_four c r.ge
  dsimp only at p
  omega

theorem four (c : Case v X Y σ) (r : dim X Y=4) : False :=
  four_no_axis c r (fun _ => fun e => four_axis c r e)
end F51

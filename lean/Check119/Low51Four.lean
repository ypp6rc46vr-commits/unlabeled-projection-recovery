import Check119.Low51Param
import Check119.Axis51Rows
set_option maxHeartbeats 1600000
namespace Low51
open F51 P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem four_axis (c : Config v X Y σ) (hd : d=5) (r : dim X Y=4)
    {g : Perm 4} (a : rank X Y g=1) : False := by
  let p i := rank X Y (σ i)
  let T := univ.filter (fun i => line X Y g ≤ line X Y (σ i))
  let S := univ.filter (fun i => p i=2 ∧ ¬line X Y g ≤ line X Y (σ i))
  have t : T.card ≤ d-1 := Low51.axis_cap c g _ (fun i hi => (mem_filter.mp hi).2)
  have ok (i) (hi : i ∈ S) : rank X Y (σ i)=2 ∧ ¬line X Y g ≤ line X Y (σ i) :=
    (mem_filter.mp hi).2
  have lo (i) : 3 ≤ p i + (if i ∈ T then 2 else 0) + (if i ∈ S then 1 else 0) := by
    have pos : 1 ≤ p i := c.pos _
    by_cases h : i ∈ T
    · rw [if_pos h];omega
    have ne : ¬line X Y g ≤ line X Y (σ i) := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    have b : p i ≠ 1 := fun e => ne (axes_four c.cx c.off r.ge a e).le
    by_cases eq : p i=2
    · rw [if_pos (show i ∈ S from mem_filter.mpr ⟨mem_univ _,eq,ne⟩)];omega
    omega
  have w := sum_le_sum (s:=univ) (fun i _ => lo i)
  simp only [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,sum_ite_mem,univ_inter,mul_one] at w

  have u := c.cap g
  rw [r,a] at u
  change (∑ i,p i) < d*4+7 at u

  let f (i : S) := σ i.val
  let D (i : S) := L g ⊓ L (f i)
  let A := dual X Y g
  have edge (x y) : (univ.filter fun i => f i x=y).card ≤ d-1 := by
    apply le_trans _ (c.edge x y)
    apply card_le_card_of_injOn (fun i : S => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact Subtype.val_injective.injOn
  have dis (i : S) (j) : g j ≠ f i j := fun e => (ok i i.property).2 (common_le c.off a e)
  have pair (i : S) := axis_pair c a (ok i i.property).2 (.inr ⟨r,(ok i i.property).1⟩)
  have sz (i : S) : count (D i)=2 := (pair i).2.1
  have eq (i : S) : A ⊓ dual X Y (f i) = D i := by
    have sub : A ⊓ dual X Y (f i) ≤ D i := inf_le_inf (show A ≤ L g from inf_le_right)
      (show dual X Y (f i) ≤ L (f i) from inf_le_right)
    exact eq_of_le_of_finrank_eq sub ((pair i).1.trans (sz i).symm)
  have mem (i : S) : D i ≤ A := (eq i).ge.trans inf_le_left
  have gen (i : S) (E : FieldQ) : Gen E (D i) := (L_gen E _).inf (L_gen E _)
  have k : count (K X Y)=5 := by have : dim X Y + count (K X Y)=9 := dimK X Y c.cx;omega
  have ad : count A=4 := by have := count_dual X Y g;unfold A;omega
  have b (i : S) : count (dual X Y (f i))=3 := by
    have : rank X Y (f i)=2 := (ok i i.property).1
    have := count_dual X Y (f i);omega
  have price' (E : FieldQ) (l : ℕ) (q : Algebra.trdeg ℚ E ≤ (l:Cardinal)) (ag : Gen E A) (i : S) :
      (∑ i,p i)<d*4+(l+2) := by
    let B := dual X Y (f i)
    obtain ⟨F,inc,cost,bg⟩ := (gen i E).grow (L_gen E (f i))
      (show D i ≤ B from (eq i).ge.trans inf_le_right) (show B ≤ L (f i) from inf_le_right) q
    have bd : count B=3 := b i
    have al : A ⊔ B = K X Y := by
      apply eq_of_le_of_finrank_eq (show A ⊔ B ≤ K X Y from sup_le inf_le_left inf_le_left)
      change count _ = count _
      have e : count (A ⊔ B)+count (A ⊓ B)=count A+count B := finrank_sup_add_finrank_inf_eq A B
      have t : count (A ⊓ B)=2 := (congrArg count (eq i)).trans (sz i)
      omega
    have le : Algebra.trdeg ℚ F ≤ ((l+2:ℕ):Cardinal) := by
      refine cost.trans (Nat.cast_le.mpr ?_)
      change l+(count B-count (D i))*(count (L (f i))-count B) ≤ l+2
      rw [bd,sz,show count (L (f i))=5 from dimL _]
    have z := transfer c (show Gen F (K X Y) from al ▸ (ag.mono inc).sup bg) le
    rw [r] at z
    exact z
  obtain ⟨E,zero⟩ := Q122.rational_field
  obtain ⟨i,j,no⟩ := Axis51.two g f (by rw [Fintype.card_coe];omega : d-1 < Fintype.card S) edge dis sz
  have l : 3 ≤ count (D i ⊔ D j) := by
    have t : D j < D i ⊔ D j := lt_of_le_not_ge le_sup_right
      (fun e => no (le_sup_left.trans (e.trans inf_le_right)))
    exact lt_of_eq_of_lt (sz j).symm (finrank_lt_finrank_of_lt t)
  obtain ⟨E₁,_,fee₁,g₁⟩ := ((gen i E).sup (gen j E)).grow (L_gen E g) (sup_le (mem i) (mem j))
    (show A ≤ L g from inf_le_right) zero
  have le₁ : Algebra.trdeg ℚ E₁ ≤ ((1:ℕ):Cardinal) := by
    refine fee₁.trans (Nat.cast_le.mpr ?_)
    change 0+(count A-count (D i ⊔ D j))*(count (L g)-count A)≤1
    rw [ad,show count (L g)=5 from dimL g]
    omega
  have first := price' _ _ le₁ g₁ i
  obtain ⟨x,y,z,t3⟩ := Axis51.three g f (by rw [Fintype.card_coe];omega : 2*(d-1)<Fintype.card S) edge dis sz
  have al := eq_of_le_of_finrank_le (sup_le (sup_le (mem x) (mem y)) (mem z)) (ad.le.trans t3)
  have ag : Gen E A := al ▸ ((gen x E).sup (gen y E)).sup (gen z E)
  have last := price' E 0 zero ag i
  have m := c.m
  have lo' := Q122.cost_lb p 1 (fun i => c.pos _)
  have row : (univ.filter fun i => p i=1).card ≤ d-1 := Low51.rows_four c r.ge
  omega
end Low51

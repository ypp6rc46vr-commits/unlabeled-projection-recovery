import Check119.Small51Plain
set_option maxHeartbeats 1650000
namespace Small51
open P50 F51 Iso51 Module Submodule Algebra Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
    {g : Perm 4}

theorem axis (c : Low51.Config v X Y σ) (hd : d=4) (ext : Extends (M X Y))
    (a : rank X Y g=1) : False := by
  subst d
  let p i := rank X Y (σ i)
  let T := univ.filter (fun i => line X Y g ≤ line X Y (σ i))
  let S := univ.filter (fun i => p i=2 ∧ ¬line X Y g ≤ line X Y (σ i))
  have co : Fintype.card I=10 := c.m
  have t : T.card ≤ 3 := Low51.axis_cap c g _ (fun i hi => (mem_filter.mp hi).2)
  have ok (i) (hi : i ∈ S) : rank X Y (σ i)=2 ∧ ¬line X Y g ≤ line X Y (σ i) :=
    (mem_filter.mp hi).2
  have low := c.middle.1
  have high : dim X Y ≤ 4 := (finrank_le (hull X Y)).trans (by simp [Vec])
  have cover (i) (hi : p i=1) : i ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra n
    by_cases k : dim X Y=4
    · exact n (P50Perm.axes_four c.cx c.off k.ge a hi).le
    exact Low51.two_axes c (by omega) a hi n
  have b : 17 ≤ ∑ i,p i := by
    have h := Q122.cost_lb p 1 (fun i => c.pos _)
    have l : (univ.filter fun i => p i=1).card ≤ T.card :=
      card_le_card (fun i h => cover i (mem_filter.mp h).2)
    omega
  have lo (i) : 3 ≤ p i + (if i ∈ T then 2 else 0) + (if i ∈ S then 1 else 0) := by
    have pos : 1 ≤ p i := c.pos _
    by_cases h : i ∈ T
    · rw [if_pos h];omega
    have ne : ¬line X Y g ≤ line X Y (σ i) := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    have b : p i ≠ 1 := fun e => h (cover i e)
    by_cases eq : p i=2
    · rw [if_pos (show i ∈ S from mem_filter.mpr ⟨mem_univ _,eq,ne⟩)];omega
    omega
  have w := sum_le_sum (s:=univ) (fun i _ => lo i)
  simp only [sum_add_distrib,sum_const,card_univ,co,smul_eq_mul,sum_ite_mem,univ_inter,mul_one] at w
  have f := c.cap g
  rw [a] at f
  have l : (∑ i,p i)<4*dim X Y+price 4 4 (dim X Y) 1 := f
  have iso := isotropic c rfl
  have size := md c.cx Y
  have q := qd c.cx Y g
  have init := basic X Y g
  have cap (k) (pr : Price (M X Y) k) : (∑ i,p i)<4*dim X Y+k := limit c pr
  let h (i : S) := σ i.val
  have dis (i : S) (j) : g j ≠ h i j := fun e => (ok i i.property).2 (P50Perm.common_le c.off a e)
  rcases (show dim X Y=3 ∨ dim X Y=4 by omega) with r|r
  · rw [r] at l
    norm_num [price] at l
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
    have av := (ok i hi).1
    have e : count (L g ⊓ L (σ i)) ≤ 2 := (P50Perm.disjoint_five _ _ (dis ⟨i,hi⟩)).1
    have z : count (Q X Y g)=3 := by omega
    have y : count (Q X Y (σ i))+2=count (M X Y) := by have := qd c.cx Y (σ i);omega
    rcases paired iso z y (e.trans (by decide : 2 ≤ 3)) with u|u
    · rw [size,r] at u
      have := cap _ u;omega
    have := cap _ (ext.single (relax u e) inf_le_left z (by omega))
    omega
  have z : count (Q X Y g)=4 := by omega
  rw [z] at init
  have first := cap _ (ext.single init inf_le_left z (by omega))
  have edge (x y) : (univ.filter fun i => h i x=y).card ≤ 3 := by
    apply le_trans _ (c.edge x y)
    apply card_le_card_of_injOn (fun i : S => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact Subtype.val_injective.injOn
  have mk : M X Y = K X Y := by
    have u : M X Y ≤ K X Y := by simpa [M,reverse] using iso
    apply eq_of_le_of_finrank_eq u
    have : dim X Y + count (K X Y)=9 := dimK X Y c.cx
    change count _=count _
    omega
  let D i := L g ⊓ L (h i)
  have pair (i : S) := Low51.axis_pair c a (ok i i.property).2 (.inr ⟨r,(ok i i.property).1⟩)
  have sz (i : S) : count (D i)=2 := (pair i).2.1
  have mem (i : S) : D i ≤ Q X Y g := by
    have sub : dual X Y g ⊓ dual X Y (h i) ≤ D i := inf_le_inf (show dual X Y g ≤ L g from inf_le_right)
      (show dual X Y (h i) ≤ L (h i) from inf_le_right)
    have e := eq_of_le_of_finrank_eq sub ((pair i).1.trans (sz i).symm)
    unfold Q;rw [mk];exact e.ge.trans inf_le_left
  obtain ⟨i,j,no⟩ := Axis51.two g h (by rw [Fintype.card_coe];omega : 3 < Fintype.card S) edge dis sz
  have l : 3 ≤ count (D i ⊔ D j) := by
    have e : D j < D i ⊔ D j := lt_of_le_not_ge le_sup_right
      (fun e => no (le_sup_left.trans (e.trans inf_le_right)))
    exact lt_of_eq_of_lt (sz j).symm (finrank_lt_finrank_of_lt e)
  have gen (i : S) (E : FieldQ) : Gen E (D i) := (L_gen E _).inf (L_gen E _)
  have u := raise (start (fun E => (gen i E).sup (gen j E))) (fun E _ => L_gen E g)
    (sup_le (mem i) (mem j)) inf_le_right
  rw [z,show count (L g)=5 from dimL g] at u
  have last := cap _ (ext.single (relax u (by omega : _ ≤ 1)) inf_le_left z (by omega))
  omega
end Small51

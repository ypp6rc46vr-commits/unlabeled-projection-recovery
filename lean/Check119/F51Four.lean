import Check119.F51Thin
namespace F51
open P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}


theorem far (c : Case v X Y σ) (S : Finset I) (big : 6*(d-1)<2*S.card+3) :
    ∃ i ∈ S,∃ j ∈ S,count (L (σ i) ⊓ L (σ j)) ≤ 2 := by
  by_contra! no
  let f := fun i : ↥S => σ i.val
  have h (a b) : (univ.filter fun i => f i a=b).card ≤ d-1 := by
    let U := univ.filter (fun i => f i a=b)
    apply le_trans _ (c.edge a b)
    apply card_le_card_of_injOn (fun i : ↥S => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact Subtype.val_injective.injOn
  have t (i j : ↥S) : 3 ≤ cycles ((f i)⁻¹*f j) := by
    rw [←dim_five];exact no _ i.property _ j.property
  have := c.hd
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
  have u := P50Perm.bound f h t ⟨i,hi⟩
  rw [Fintype.card_coe] at u
  omega

theorem four_no_axis (c : Case v X Y σ) (r : dim X Y=4)
    (no : ∀ i,rank X Y (σ i)≠1) : False := by
  let p i := rank X Y (σ i)
  let S := univ.filter fun i => p i=2
  have ok (i) (hi : i ∈ S) : rank X Y (σ i) = 2 := (mem_filter.mp hi).2
  have pos (i) : 2 ≤ p i := Nat.lt_of_le_of_ne (c.pos _) (no i).symm
  have l : 3*Fintype.card I ≤ (∑ i,p i)+S.card := Q122.cost_lb p 2 pos
  have hd := c.hd
  have m := c.m
  obtain ⟨i,hi⟩ : S.Nonempty := by
    rcases c.remaining with h|h|h
    · have := h.1;omega
    · rcases h.2.2 with ⟨i,hi⟩|⟨_,i,hi⟩
      · exact False.elim (no i hi)
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have := h.1;omega
  have u := c.cap (σ i)
  rw [r,ok i hi] at u
  change (∑ j,p j) < d*4+12 at u
  obtain ⟨j,hj,ne⟩ : ∃ j ∈ S,σ i ≠ σ j := by
    by_contra! all
    have a : S.card ≤ d-1 := (card_le_card (show S ⊆ univ.filter fun j => σ j 0=σ i 0 from
      fun j h => mem_filter.mpr ⟨mem_univ _,by rw [all j h]⟩)).trans (c.edge _ _)
    omega
  have u' : (∑ j,p j) < d*4+10 := (two_pair c r (ok i hi) (ok j hj) ne).1
  obtain ⟨a,ha,b,hb,e⟩ := far c S (by omega)
  have diff : σ a ≠ σ b := by
    intro z
    rw [z,inf_idem] at e
    have h : count (L (σ b))=5 := dimL _
    omega
  have u'' : (∑ j,p j) < d*4+8 := (two_pair c r (ok a ha) (ok b hb) diff).2 e
  have := Q122.total_lb p 2 pos
  omega

theorem away (c : Case v X Y σ) (r : dim X Y=4)
    {g : Perm 4} (a : rank X Y g=1) :
    ∃ S : Finset I, 2*(d-1)<S.card ∧ ∀ i ∈ S,rank X Y (σ i)=2 ∧ ¬line X Y g ≤ line X Y (σ i) := by
  let p i := rank X Y (σ i)
  let T := univ.filter (fun i => line X Y g ≤ line X Y (σ i))
  let S := univ.filter (fun i => p i=2 ∧ ¬line X Y g ≤ line X Y (σ i))
  have t : T.card ≤ d-1 := axis_cap c g _ (fun i hi => (mem_filter.mp hi).2)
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
  have hd := c.hd
  have u := c.cap g
  rw [r,a] at u
  change (∑ i,p i) < d*4+7 at u
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
  have b := ok i hi
  have q : (∑ i,p i)<d*dim X Y+4 := (axis_pair c a b.2 (.inr ⟨r,b.1⟩)).2.2
  rw [r] at q
  exact ⟨S,by omega,ok⟩
end F51

import Check119.Hex52Five
import Check119.Hex52Low
import Check119.HexAxis52
import Check119.HexMulti52Main
import Check119.P50Two
set_option maxHeartbeats 1000000
namespace Hex52.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}
  {g h : Perm 5}

theorem two_axis_cost (c : Case v X Y σ) (a : rank X Y g=1) (b : rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (lo : 3 ≤ dim X Y) :
    (dim X Y=3 ∧ (∑ i,rank X Y (σ i)) < d*3+7) ∨
    (dim X Y=4 ∧ (∑ i,rank X Y (σ i)) < d*4+4) := by
  obtain ⟨hi,e⟩ := c.two_info a b ne
  have x : count (dual X Y g)=5 := by have := count_dual X Y g;omega
  have y : count (dual X Y h)=5 := by have := count_dual X Y h;omega
  obtain ⟨_,u,_,_,z,t⟩ := two_bound c g h
  rw [x,y] at t
  have j : 2 ≤ count (dual X Y g ⊓ dual X Y h) := by omega
  have j' := u.trans e
  interval_cases dim X Y <;> interval_cases count (dual X Y g ⊓ dual X Y h) <;> unfold fee cost at t <;> omega

theorem plane_rows (c : Case v X Y σ) (a : rank X Y g=1) (b : rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (lo : 3 ≤ dim X Y) :
    (univ.filter fun i => rank X Y (σ i)=1).card < 2*d+2 := by
  let S := univ.filter fun i => rank X Y (σ i)=1
  let W := line X Y g ⊔ line X Y h
  have sz : finrank ℝ W=2 := axisSum a b ne
  have sub (i : S) : X 0-Y (σ i 0) ∈ W := by
    have l : line X Y (σ i) ≤ W := by
      by_contra n
      exact c.three_axis a b ne (mem_filter.mp i.property).2 n
    exact l (step_in X Y _ _)
  obtain ⟨k,kout⟩ : ∃ k,X 0-Y k ∉ W := by
    by_contra! all
    have f := c.centerIn (g:=g) (U:=W) le_sup_left (fun i => by
      have e : X i-Y (g i) ∈ W := (show line X Y g ≤ W from le_sup_left) (step_in _ _ _ i)
      simpa using W.sub_mem e (all (g i)))
    exact (show ¬ dim X Y ≤ 2 by omega) ((finrank_mono f).trans sz.le)
  have pick (i : S) : ∃ j, k.succAbove j=σ i 0 :=
    Fin.exists_succAbove_eq (show σ i 0≠k from fun e => kout (e ▸ sub i))
  choose j hj using pick
  let Z (l : Fin 5) := if X 0-Y (k.succAbove l) ∈ W then X 0-Y (k.succAbove l) else X 0-Y (g 0)
  have nz (l) : Z l ≠ 0 := by unfold Z;split <;> exact sub_ne_zero.mpr (c.off _ _)
  have le : span ℝ (Set.range Z) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨l,rfl⟩
    unfold Z
    split
    · assumption
    exact (show line X Y g ≤ W from le_sup_left) (step_in _ _ _ _)
  let w : S × Fin d → ℝ := v ∘ (fun z => (z.1.val,z.2))
  have aw : AlgebraicIndependent ℚ w := c.alg.comp _ (fun x y t =>
    Prod.ext (Subtype.ext (congrArg Prod.fst t)) (congrArg (fun z : I × Fin d => z.2) t))
  rw [←Fintype.card_coe]
  apply five_rays w aw Z nz ((finrank_mono le).trans sz.le) j
  intro i
  unfold Z
  rw [hj,if_pos (sub i)]
  exact c.z i 0

theorem four_only (c : Case v X Y σ) (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (r : dim X Y=4) {l : P50.Perm 5}
    (t : P50.rank X Y l=1) (u : ¬ line X Y g ≤ line X Y l)
    (w : ¬ line X Y h ≤ line X Y l) : False := by
  let W := Plane X Y g h
  let U := W ⊔ line X Y l
  have gw : line X Y g ≤ W := le_sup_left
  have hw : line X Y h ≤ W := le_sup_right
  have wu : W ≤ U := le_sup_left
  have gh (i) : g i ≠ h i := fun e =>
    ne (eq_of_le_of_finrank_eq (c.common a e) (a.trans b.symm))
  have gl (i) : g i ≠ l i := fun e => u (c.common a e)
  have hl (i) : h i ≠ l i := fun e => w (c.common b e)
  have two (i) : 2 ≤ (near X Y W i).card := by
    have sub : ({g i,h i} : Finset (Fin 6)) ⊆ near X Y W i := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,gw (step_in _ _ _ i)⟩
      exact mem_filter.mpr ⟨mem_univ _,hw (step_in _ _ _ i)⟩
    simpa [gh i] using card_le_card sub
  have three (i) : 3 ≤ (near X Y U i).card := by
    have sub : ({g i,h i,l i} : Finset (Fin 6)) ⊆ near X Y U i := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,wu (gw (step_in _ _ _ i))⟩
      · exact mem_filter.mpr ⟨mem_univ _,wu (hw (step_in _ _ _ i))⟩
      exact mem_filter.mpr ⟨mem_univ _,mem_sup_right (step_in _ _ _ i)⟩
    simpa [gh i,gl i,hl i] using card_le_card sub
  have size : finrank ℝ W=2 := axisSum a b ne
  have all (j) : X j-X 0 ∈ U := by
    by_contra far
    have := c.atMostThree gw size j (nearCover wu (gw.trans wu) two three far)
    omega
  have lower : dim X Y ≤ finrank ℝ U := finrank_mono (c.centerIn (gw.trans wu) all)
  have upper := finrank_sup_add_finrank_inf_eq W (line X Y l)
  unfold U at lower
  unfold P50.rank at t
  omega

theorem free_two (c : Case v X Y σ) (a : rank X Y g=1) (b : rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (lo : 3 ≤ dim X Y) :
    dim X Y=4 ∧ ∃ i, rank X Y (σ i)=2 ∧ ¬ line X Y g ≤ line X Y (σ i) ∧ ¬ line X Y h ≤ line X Y (σ i) := by
  have m := c.m
  have hd := c.hd
  have pos (i) := c.pos (σ i)
  rcases c.two_axis_cost a b ne lo with ⟨r,t⟩|⟨r,t⟩
  · have := c.plane_rows a b ne lo
    have := Q122.cost_lb _ 1 pos
    omega
  refine ⟨r,?_⟩
  by_contra! no
  let A := univ.filter fun i => line X Y g ≤ line X Y (σ i)
  let B := univ.filter fun i => line X Y h ≤ line X Y (σ i)
  have u := c.axis_cap g A (fun i hi => (mem_filter.mp hi).2)
  have w := c.axis_cap h B (fun i hi => (mem_filter.mp hi).2)
  have f (i) : 3 ≤ rank X Y (σ i) + (if i ∈ A then 2 else 0) +
      (if i ∈ B then 2 else 0) := by
    have := pos i
    by_cases p : i ∈ A
    · rw [if_pos p];omega
    by_cases q : i ∈ B
    · rw [if_pos q];omega
    have ng : ¬line X Y g ≤ line X Y (σ i) := fun t => p (mem_filter.mpr ⟨mem_univ _,t⟩)
    have nh : ¬line X Y h ≤ line X Y (σ i) := fun t => q (mem_filter.mpr ⟨mem_univ _,t⟩)
    have t : rank X Y (σ i) ≠ 2 := fun l => nh (no i l ng)
    have t : rank X Y (σ i) ≠ 1 := fun l => c.four_only a b ne r l ng nh
    omega
  have o := sum_le_sum (s:=univ) fun i _ => f i
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_mem,univ_inter] at o
  omega

theorem axes (c : Case v X Y σ) (lo : 3 ≤ dim X Y) (hi : dim X Y ≤ 6)
    (a : rank X Y g=1) : False := by
  by_cases only : ∀ i,rank X Y (σ i)=1 → line X Y (σ i)=line X Y g
  · rcases (show dim X Y=3 ∨ dim X Y=4 ∨ dim X Y=5 ∨ dim X Y=6 by omega) with r|r|r|r
    · have u := (HexAxis52.lower c g only).1
      have v := c.cap g
      rw [r,a] at v
      norm_num [price] at v
      have := c.hd
      omega
    · exact HexAxis52.four c r a only
    · exact HexAxis52.five c r a only
    exact HexAxis52.six c r a only
  push Not at only
  obtain ⟨i,b,ne⟩ := only
  obtain ⟨r,j,t,u,w⟩ := c.free_two a b (Ne.symm ne) lo
  exact c.four_split a b (Ne.symm ne) r t u w

theorem reduce (c : Case v X Y σ) :
    dim X Y=6 ∧ (∀ g,2 ≤ rank X Y g) ∧ ∃ i,rank X Y (σ i)=2 := by
  have lo : 3 ≤ dim X Y := by
    by_contra! small
    have := exclude_two v c.alg X Y c.off σ c.z (by omega)
    have := c.hd;have := c.m;omega
  have hi := high v c.alg c.hd c.m X Y c.cx c.cy c.off σ c.z c.edge
  have pos (g) : 2 ≤ rank X Y g := by
    have := c.pos g
    by_contra! no
    exact c.axes (g:=g) lo hi (by omega)
  obtain ⟨mid,ex⟩ := c.no_axis lo hi (fun i => pos (σ i))
  refine ⟨?_,pos,ex⟩
  by_contra n
  exact c.five (by omega) (fun i => pos (σ i)) ex
end Hex52.Case

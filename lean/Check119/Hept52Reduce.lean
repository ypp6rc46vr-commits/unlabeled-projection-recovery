import Check119.Hept52Low
import Check119.Hept52Six
import Check119.HeptAxes52Main
import Check119.HeptAxis52Main
set_option maxHeartbeats 2500000
namespace Hept52.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h : Perm 6}

theorem plane_rows (c : Case v X Y σ) (r : dim X Y=3) (a : rank X Y g=1) (b : rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) :
    (univ.filter fun i => rank X Y (σ i)=1).card < 2*d+4 := by
  let S := univ.filter fun i => rank X Y (σ i)=1
  let W := line X Y g ⊔ line X Y h
  have sz : finrank ℝ W=2 := axisSum a b ne
  have sub (i : S) : X 0-Y (σ i 0) ∈ W := by
    have l : line X Y (σ i) ≤ W := by
      by_contra n
      exact c.three r a b ne (mem_filter.mp i.property).2 n
    exact l (step_in X Y _ _)
  let Z (l : Fin 7) := if X 0-Y l ∈ W then X 0-Y l else X 0-Y (g 0)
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
  apply seven_rays w aw Z nz ((finrank_mono le).trans sz.le) (fun i => σ i 0)
  intro i
  unfold Z
  rw [if_pos (sub i)]
  exact c.z i 0

theorem axis (c : Case v X Y σ) (lo : 3 ≤ dim X Y) (a : rank X Y g=1) : False := by
  have ub := (bounds X Y g c.cx c.cy).1
  have hd := c.hd
  have m := c.m
  have cap := c.cap g
  have low := Q122.cost_lb (fun i => rank X Y (σ i)) 1 (fun i => c.pos _)
  dsimp only at low
  rcases (show dim X Y ≤ 4 ∨ dim X Y=5 ∨ dim X Y=6 ∨ dim X Y=7 by omega) with r|r|r|r
  · by_cases only : ∀ i,rank X Y (σ i)=1 → line X Y (σ i)=line X Y g
    · have t := c.axis_cap g (univ.filter fun i => rank X Y (σ i)=1)
        (fun i hi => (only i (mem_filter.mp hi).2).ge)
      interval_cases dim X Y <;> rw [a] at cap <;> norm_num [price] at cap <;> omega
    push Not at only
    obtain ⟨i,b,ne⟩ := only
    rcases (show dim X Y=3 ∨ dim X Y=4 by omega) with e|e
    · have := c.plane_rows e a b (Ne.symm ne)
      rw [a,e] at cap
      norm_num [price] at cap
      omega
    exact c.four e a b (Ne.symm ne)
  · exact c.axisFive r a
  · exact c.axisSix r a
  exact c.axisSeven r a

theorem narrow {d r p : ℕ} (hd : 17 ≤ d) (a : 3 ≤ r) (b : r ≤ p+6) (t : 2 ≤ p) (u : p ≤ 6)
    (bill : p*(3*d+3) < d*r + price 6 6 r p) : p=2 ∧ 6 ≤ r ∧ r ≤ 8 := by
  have hi : r ≤ 12 := by omega
  interval_cases p <;> interval_cases r <;> norm_num [price] at * <;> omega

theorem reduce (c : Case v X Y σ) :
    (dim X Y=7 ∨ dim X Y=8) ∧ (∀ g,2 ≤ rank X Y g) ∧
    d-1 < (univ.filter fun i => rank X Y (σ i)=2).card := by
  have hd := c.hd
  have m := c.m
  have lo : 3 ≤ dim X Y := by
    by_contra! small
    have := exclude_two v c.alg X Y c.off σ c.z (by omega)
    omega
  have pos (g) : 2 ≤ rank X Y g := by
    have := c.pos g
    by_contra! no
    exact c.axis (g:=g) lo (by omega)
  have non : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ];omega)
  obtain ⟨i,_,l⟩ := exists_min_image univ (fun i => rank X Y (σ i)) non
  have t := Q122.total_lb (fun j => rank X Y (σ j)) (rank X Y (σ i)) (fun j => l j (mem_univ _))
  have cap := c.cap (σ i)
  obtain ⟨a,b⟩ := bounds X Y (σ i) c.cx c.cy
  obtain ⟨k,mid,hi⟩ := narrow hd lo a (pos _) b (by rw [←m]; exact t.trans_lt cap)
  have n : dim X Y≠6 := fun e => c.six e (fun j => pos _) ⟨i,k⟩
  have w : dim X Y=7 ∨ dim X Y=8 := by omega
  refine ⟨w,pos,?_⟩
  have l := Q122.cost_lb (fun j => rank X Y (σ j)) 2 (fun j => pos _)
  dsimp only at l
  rcases w with r|r <;> rw [k,r] at cap <;> norm_num [price] at cap <;> omega
end Hept52.Case

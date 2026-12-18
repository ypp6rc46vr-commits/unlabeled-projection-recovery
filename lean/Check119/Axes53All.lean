import Check119.Axes53Limit
import Check119.AxisFive53
import Check119.Hept52Low
set_option maxHeartbeats 2500000
namespace Seven53.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h : Perm 6}


theorem three (c : Case v X Y σ) (r : dim X Y=3)
    (a : rank X Y g=1) (b : rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) {l : Perm 6} (t : rank X Y l=1)
    (out : ¬ line X Y l ≤ line X Y g ⊔ line X Y h) : False := by
  let f : Fin 3 → Perm 6 := ![g,h,l]
  have sp : Plane X Y g h ⊔ line X Y l = hull X Y :=
    eq_of_le_of_finrank_eq (sup_le (sup_le (contains _ _ _) (contains _ _ _)) (contains _ _ _))
      ((thirdDim a b ne t out).trans r.symm)
  have eq : (⨆ i,Direct52.plane X Y (f i))=hull X Y := by
    rw [←sp]
    change (⨆ i,line X Y (f i)) = _
    refine le_antisymm (iSup_le ?_) (sup_le (sup_le (le_iSup (fun i => line X Y (f i)) 0)
      (le_iSup (fun i => line X Y (f i)) 1)) (le_iSup (fun i => line X Y (f i)) 2))
    intro i
    fin_cases i
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    exact le_sup_right
  apply c.limited f
  refine ⟨c.off,?_,by rw [eq];exact r,?_⟩
  · intro i
    fin_cases i
    · exact a
    · exact b
    exact t
  intro i k
  rw [eq]
  exact sub_mem (subset_span (Or.inl (Set.mem_range_self _))) (subset_span (Or.inr (Set.mem_range_self _)))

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
  apply Hept52.seven_rays w aw Z nz ((finrank_mono le).trans sz.le) (fun i => σ i 0)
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

end Seven53.Case

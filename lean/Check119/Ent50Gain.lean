import Check119.Ent50Match
namespace Ent50
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]

theorem gain_large {a b : Setoid I} {i} (h : 2*(cell a i).card+2 ≤ (cell b i).card) :
    1 ≤ size a i * gain a b i := by
  have x := size_pos a i
  have y := size_pos b i
  have le : 2*size a i+2 ≤ size b i := by unfold size;exact_mod_cast h
  have q : 1 + (size a i)⁻¹ ≤ size b i/(size a i*2) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 2 * size a i + 2 := by field_simp
      _ ≤ _ := le
  have z : (2:ℝ) ≤ (size b i/(size a i*2))^(cell a i).card := by
    have l : (-2:ℝ) ≤ (size a i)⁻¹ := by linarith [inv_pos.mpr x]
    have e := one_add_mul_le_pow l (cell a i).card
    change 1 + size a i * (size a i)⁻¹ ≤ _ at e
    rw [mul_inv_cancel₀ x.ne',one_add_one_eq_two] at e
    exact e.trans (pow_le_pow_left₀ (by positivity) q _)
  have d := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) z
  rw [log_two,Real.logb_pow,Real.logb_div y.ne' (by positivity),
    Real.logb_mul x.ne' (by norm_num),log_two,←sub_sub] at d
  exact d

theorem gain_upper [Nonempty I] {a b : Setoid I} (ab : a ≤ b) (p : Equiv.Perm I)
    (hb : ∀ i,b.r i (p i)) (ha : ∀ i,¬a.r i (p i))
    (low : mass b-mass a < 1+1/(Fintype.card I:ℝ)) (i : I) :
    (cell b i).card ≤ 2*(cell a i).card + 1 := by
  have up : ∑ j,gain a b j < 1 := by
    rw [sum_gain,← lt_div_iff₀ (count_pos I)]
    linarith
  have lo : size a i * gain a b i ≤ ∑ j,gain a b j := by
    have h (j) (hj : j ∈ cell a i) : gain a b j = gain a b i := by
      have t := mem_cell.mp hj
      have u := Setoid.le_def.mp ab t
      rw [gain,gain,size_eq t,size_eq u]
    have z := sum_le_sum_of_subset_of_nonneg (subset_univ (cell a i))
      (fun j _ _ => gain_nonneg (doubled ab p hb ha) j)
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul] at z
    exact z
  by_contra! t
  exact (lo.trans_lt up).not_ge (gain_large (by omega))

theorem three_blocks {a b : Setoid I} (ab : a ≤ b) {i j k : I} (ij : b.r i j) (ik : b.r i k)
    (u : ¬a.r i j) (v : ¬a.r i k) (w : ¬a.r j k) :
    (cell a i).card+(cell a j).card+(cell a k).card ≤ (cell b i).card := by
  have dis (x y) (n : ¬a.r x y) : Disjoint (cell a x) (cell a y) := by
    apply disjoint_left.mpr
    intro t xt yt
    exact n (a.iseqv.trans (mem_cell.mp xt) (a.iseqv.symm (mem_cell.mp yt)))
  rw [←card_union_of_disjoint (dis i j u),←card_union_of_disjoint
    (disjoint_union_left.mpr ⟨dis i k v,dis j k w⟩)]
  have sub (x) (h : b.r i x) : cell a x ⊆ cell b i := fun _ z =>
    mem_cell.mpr (b.iseqv.trans h (Setoid.le_def.mp ab (mem_cell.mp z)))
  exact card_le_card (union_subset (union_subset (sub i (b.iseqv.refl _)) (sub j ij)) (sub k ik))

theorem transverse [Nonempty I] (a b : Setoid I) (ab : a ≤ b) (p : Equiv.Perm I)
    (hb : ∀ i,b.r i (p i)) (ha : ∀ i,¬a.r i (p i))
    (low : mass b-mass a < 1+1/(Fintype.card I:ℝ)) :
    ∀ i j, a.r i j → a.r (p i) (p j) := by
  intro i j h
  by_contra no
  have ne : i≠j := fun e => no (e ▸ a.iseqv.refl _)
  have two : 2 ≤ (cell a i).card :=
    one_lt_card_iff_nontrivial.mpr ⟨i,cell_self _ _,j,mem_cell.mpr h,ne⟩
  have w := b.iseqv.trans (Setoid.le_def.mp ab h) (hb j)
  have k := three_blocks ab (hb i) w (ha i) (fun t => ha j (a.iseqv.trans (a.iseqv.symm h) t)) no
  have x := gain_upper ab p hb ha low (p i)
  have y := gain_upper ab p hb ha low (p j)
  rw [←cell_eq (hb i)] at x
  rw [←cell_eq w] at y
  omega

end
end Ent50
#print axioms Ent50.gain_large
#print axioms Ent50.gain_upper
#print axioms Ent50.three_blocks
#print axioms Ent50.transverse

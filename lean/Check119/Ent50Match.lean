import Check119.Ent50Rel
namespace Ent50
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]

theorem log_two : Real.logb 2 2=1 := div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'

theorem doubled {a b : Setoid I} (ab : a ≤ b) (p : Equiv.Perm I)
    (hb : ∀ i,b.r i (p i)) (ha : ∀ i,¬a.r i (p i)) (i : I) :
    2*(cell a i).card ≤ (cell b i).card := by
  let S := cell a i
  have dis : Disjoint S (S.image p) := by
    rw [disjoint_left]
    intro j x y
    obtain ⟨k,hk,rfl⟩ := mem_image.mp y
    exact ha k (a.iseqv.trans (a.iseqv.symm (mem_cell.mp hk)) (mem_cell.mp x))
  have le : S ∪ S.image p ⊆ cell b i := by
    intro j hj
    rcases mem_union.mp hj with t|t
    · exact mem_cell.mpr (Setoid.le_def.mp ab (mem_cell.mp t))
    obtain ⟨k,hk,rfl⟩ := mem_image.mp t
    exact mem_cell.mpr (b.iseqv.trans (Setoid.le_def.mp ab (mem_cell.mp hk)) (hb k))
  have q := card_le_card le
  rw [card_union_of_disjoint dis,card_image_of_injective _ p.injective,←two_mul] at q
  exact q

def gain (a b : Setoid I) (i : I) := Real.logb 2 (size b i) - Real.logb 2 (size a i) - 1

theorem gain_nonneg {a b : Setoid I} (h : ∀ i,2*(cell a i).card ≤ (cell b i).card)
    (i : I) : 0 ≤ gain a b i := by
  have le : 2 * size a i ≤ size b i := by unfold size;exact_mod_cast h i
  have v := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (mul_pos (by norm_num) (size_pos _ _)) le
  rw [Real.logb_mul (by norm_num) (size_pos a i).ne',log_two] at v
  unfold gain
  linarith

theorem sum_gain [Nonempty I] (a b : Setoid I) :
    ∑ i,gain a b i = (mass b - mass a - 1)*Fintype.card I := by
  unfold gain
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_mul,sub_mul,
    mass_mul,mass_mul,mul_one,one_mul]

theorem mass_pair [Nonempty I] {a b : Setoid I} (ab : a ≤ b) (p : Equiv.Perm I)
    (hb : ∀ i,b.r i (p i)) (ha : ∀ i,¬a.r i (p i)) : 1 ≤ mass b - mass a := by
  have q := sum_nonneg (s:=univ) (fun i _ => gain_nonneg (doubled ab p hb ha) i)
  rw [sum_gain] at q
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left q (count_pos I))

variable {V : Type} [AddCommGroup V] [Module ℝ V] (X : I → V) [Nonempty I]

theorem f_pair (W : Submodule ℝ V) (p : Equiv.Perm I)
    (hb : ∀ i,X i-X (p i) ∈ W) (ha : ∀ i,X i≠X (p i)) : 1 ≤ f X W :=
  mass_pair (rel_mono X bot_le) p hb (fun i h => ha i ((rel_bot X i _).mp h))

theorem collision {i j} (ne : i ≠ j) (eq : X i = X j) :
    2 / (Fintype.card I:ℝ) ≤ mass (rel X ⊥) := by
  let a := rel X ⊥
  have mem : j ∈ cell a i := mem_cell.mpr ((rel_bot X _ _).mpr eq)
  have sm : 2 ≤ (cell a i).card :=
    one_lt_card_iff_nontrivial.mpr ⟨i,cell_self _ _,j,mem,ne⟩
  have le : (2:ℝ) ≤ size a i := by unfold size;exact_mod_cast sm
  have h : 1 ≤ Real.logb 2 (size a i) := log_two.symm.trans_le
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) le)
  apply (div_le_iff₀ (count_pos I)).mpr
  rw [mass_mul]
  have k := sum_le_sum_of_subset_of_nonneg (f:=fun t => Real.logb 2 (size a t))
    (subset_univ ({i,j} : Finset I)) (fun t _ _ => Real.logb_nonneg (by norm_num) (size_one a t))
  apply le_trans _ k
  rw [sum_pair ne,←size_eq (mem_cell.mp mem)]
  linarith

omit [Nonempty I] in
theorem injective_zero (inj : Function.Injective X) : mass (rel X ⊥) = 0 := by
  have eq (i) : cell (rel X ⊥) i = {i} := by
    ext j
    rw [mem_cell,rel_bot,inj.eq_iff,mem_singleton,eq_comm]
  simp [mass,size,eq,Real.logb_one]

end
end Ent50
#print axioms Ent50.log_two
#print axioms Ent50.doubled
#print axioms Ent50.gain_nonneg
#print axioms Ent50.sum_gain
#print axioms Ent50.mass_pair
#print axioms Ent50.f_pair
#print axioms Ent50.collision
#print axioms Ent50.injective_zero

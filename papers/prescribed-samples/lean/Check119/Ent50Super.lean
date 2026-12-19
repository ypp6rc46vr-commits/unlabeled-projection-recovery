import Check119.Ent50Base
namespace Ent50
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]

def joint (a b : Setoid I) (i j k : I) : ℝ :=
  if a.r i j ∧ b.r i k then (size (a⊓b) i)⁻¹ else 0

def density (c : Setoid I) (j k : I) : ℝ :=
  if c.r j k then (size c j)⁻¹ else 0

theorem joint_le (a b : Setoid I) (j k : I) : ∑ i, joint a b i j k ≤ 1 := by
  by_cases e : ∃ x, a.r x j ∧ b.r x k
  · obtain ⟨x,u,v⟩ := e
    have eq (i) : joint a b i j k = if i ∈ cell (a⊓b) x then (size (a⊓b) x)⁻¹ else 0 := by
      have h : i ∈ cell (a⊓b) x ↔ a.r i j ∧ b.r i k := by
        rw [mem_cell]
        change a.r x i ∧ b.r x i ↔ _
        exact ⟨fun z => ⟨a.iseqv.trans (a.iseqv.symm z.1) u,b.iseqv.trans (b.iseqv.symm z.2) v⟩,
          fun z => ⟨a.iseqv.trans u (a.iseqv.symm z.1),b.iseqv.trans v (b.iseqv.symm z.2)⟩⟩
      by_cases z : i ∈ cell (a⊓b) x
      · rw [joint,if_pos (h.mp z),if_pos z,size_eq (mem_cell.mp z)]
      rw [joint,if_neg (mt h.mpr z),if_neg z]
    simp_rw [eq]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact (mul_inv_cancel₀ (size_pos _ _).ne').le
  have h (i) : ¬(a.r i j ∧ b.r i k) := fun q => e ⟨i,q⟩
  simp [joint,h]

theorem density_sum (c : Setoid I) (j : I) : ∑ k, density c j k = 1 := by
  unfold density
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (size_pos c j).ne'

theorem split_ratio {a b c : Setoid I} (ac : a ≤ c) (bc : b ≤ c) (i : I) :
    ∑ j, ∑ k, joint a b i j k * density c j k =
      (size a i*size b i)/(size (a⊓b) i*size c i) := by
  let q := (size (a⊓b) i)⁻¹ * (size c i)⁻¹
  have eq (j k) : joint a b i j k * density c j k =
      if a.r i j then if b.r i k then q else 0 else 0 := by
    by_cases x : a.r i j
    · by_cases y : b.r i k
      · have r := Setoid.le_def.mp ac x
        have t := c.iseqv.trans (c.iseqv.symm r) (Setoid.le_def.mp bc y)
        simp only [joint,density,if_pos (And.intro x y),if_pos t,if_pos x,if_pos y,q,size_eq r]
      simp [joint,x,y]
    simp [joint,x]
  have row (j) : ∑ k, joint a b i j k * density c j k =
      if a.r i j then size b i * q else 0 := by
    simp_rw [eq]
    by_cases h : a.r i j
    · simp only [if_pos h]
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl
    simp [h]
  simp_rw [row]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change size a i * (size b i * q) = _
  unfold q
  rw [div_eq_mul_inv,mul_inv]
  ring

theorem ratio_sum {a b c : Setoid I} (ac : a ≤ c) (bc : b ≤ c) :
    ∑ i, (size a i*size b i)/(size (a⊓b) i*size c i) ≤ Fintype.card I := by
  simp_rw [←split_ratio ac bc]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : I, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [sum_comm,←density_sum c j]
      apply sum_le_sum
      intro k _
      rw [←sum_mul]
      apply mul_le_of_le_one_left _ (joint_le a b j k)
      unfold density
      split
      · exact (inv_pos.mpr (size_pos _ _)).le
      exact le_rfl
    _ = _ := by simp

theorem mass_super (a b c : Setoid I) (ac : a ≤ c) (bc : b ≤ c) :
    mass a + mass b ≤ mass (a⊓b) + mass c := by
  let r (i) := (size a i*size b i)/(size (a⊓b) i*size c i)
  have h (i) : Real.logb 2 (size a i) + Real.logb 2 (size b i) -
      (Real.logb 2 (size (a⊓b) i) + Real.logb 2 (size c i)) ≤ (r i - 1) / Real.log 2 := by
    have x := size_pos a i
    have y := size_pos b i
    have t := size_pos (a⊓b) i
    have u := size_pos c i
    rw [←Real.logb_mul x.ne' y.ne',←Real.logb_mul t.ne' u.ne',
      ←Real.logb_div (mul_pos x y).ne' (mul_pos t u).ne', Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (by positivity))
      (Real.log_pos (by norm_num)).le
  have e := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←sum_div,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one] at e
  have z := e.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ratio_sum ac bc))
    (Real.log_pos (by norm_num)).le)
  unfold mass
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right (sub_nonpos.mp z) (by positivity)
end
end Ent50
#print axioms Ent50.joint_le
#print axioms Ent50.density_sum
#print axioms Ent50.split_ratio
#print axioms Ent50.ratio_sum
#print axioms Ent50.mass_super

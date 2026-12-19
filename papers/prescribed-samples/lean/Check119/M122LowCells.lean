import Check119.M122LowSpace
import Mathlib.Tactic.Abel
noncomputable section
namespace M122Low
open Polynomial Module Submodule Finset
variable {K : Type} [Field K] {D : ℕ} {R C' : Fin 3 → K[X]} {J : Submodule K K[X]}
    {e : Fin 3 → Fin 3 → ℕ} {h H : Fin 3 → Fin 3 → K[X]}

structure Cells (D : ℕ) (R C' : Fin 3 → K[X]) (J : Submodule K K[X]) (e : Fin 3 → Fin 3 → ℕ)
    (h H : Fin 3 → Fin 3 → K[X]) : Prop where
  row : ∀ i, ∑ j, e i j = D
  col : ∀ j, ∑ i, e i j = D
  diff : ∀ i j, R i - C' j = H i j * h i j
  nz : ∀ i j, H i j ≠ 0
  dh : ∀ i j, (h i j).natDegree ≤ e i j
  top : ∀ p ∈ J, p.natDegree ≤ 2*D
  tangent : ∀ i j (q : K[X]), q.natDegree ≤ e i j → H i j * q ∈ J

theorem path (hd : 2 ≤ D) (row : ∀ i, ∑ j, e i j = D) (col : ∀ j, ∑ i, e i j = D)
    (unit : ∀ i j, e i j ≤ 1) (i j : Fin 3) :
    ∃ r b, 0 < e i b ∧ 0 < e r b ∧ 0 < e r j := by
  have hit (s : Fin 3 → ℕ) (hs : ∑ i, s i = D) : ∃ r, 0 < s r := by
    by_contra! no
    have := sum_eq_zero (s := univ) (fun r _ => Nat.eq_zero_of_le_zero (no r))
    omega
  obtain ⟨r,hr⟩ := hit (fun r => e r j) (col j)
  by_contra! bad
  have bound : ∑ b, (e i b + e r b) ≤ ∑ _ : Fin 3, 1 := by
    apply sum_le_sum
    intro b _
    have := bad r b
    have a := unit i b
    have c := unit r b
    omega
  rw [sum_add_distrib,row,row] at bound
  simp at bound
  omega

variable (A : Cells D R C' J e h H)
include A

theorem axis_pos {i j : Fin 3} (pos : 0 < e i j) : H i j ∈ axis J := by
  exact axis_mem.mpr ⟨by simpa using A.tangent i j 1 (by simp), A.tangent i j X (by simpa)⟩

theorem short (small : finrank K (axis J) ≤ 1) [FiniteDimensional K J] (i j : Fin 3) :
    e i j ≤ 1 := by
  by_contra! hi
  have sub : common (H i j) 1 ≤ axis J := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_common.mp hp
    rw [axis_mem,mul_assoc]
    exact ⟨A.tangent _ _ _ (by omega),A.tangent _ _ _ ((natDegree_mul_le ..).trans
      (by rw [natDegree_X];omega))⟩
  have sub' : axis J ≤ J := inf_le_left
  letI : FiniteDimensional K (axis J) := Submodule.finiteDimensional_of_le sub'
  have le := (Submodule.finrank_mono sub).trans small
  rw [common_dim (A.nz i j)] at le
  omega

variable [FiniteDimensional K J]
theorem graph (hd : 2 ≤ D) (small : finrank K (axis J) ≤ 1) :
    ∃ g : K[X], g ≠ 0 ∧ g.natDegree + 1 ≤ 2*D ∧ ∀ i j, R i - C' j ∈ common g 1 := by
  have p := path hd A.row A.col (short A small)
  obtain ⟨_,b,hb,_,_⟩ := p 0 0
  let g := H 0 b
  have hg : g ≠ 0 := A.nz _ _
  have ga : g ∈ axis J := axis_pos A hb
  have sub : axis J ≤ J := inf_le_left
  letI : FiniteDimensional K (axis J) := Submodule.finiteDimensional_of_le sub
  have full : common g 0 = axis J := by
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [common_dim hg];exact small)
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_common.mp hx
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq),mul_comm,C_mul']
    exact (axis J).smul_mem _ ga
  have edge (i j : Fin 3) (pos : 0 < e i j) : R i - C' j ∈ common g 1 := by
    have t := axis_pos A pos
    rw [← full] at t
    obtain ⟨q,hq,eq⟩ := mem_common.mp t
    rw [A.diff,←eq,mul_assoc]
    exact mem_common.mpr ⟨_,(natDegree_mul_le ..).trans
      ((Nat.add_le_add hq ((A.dh _ _).trans (short A small _ _))).trans (by decide)),rfl⟩
  have nd := A.top _ (axis_mem.mp ga).2
  rw [natDegree_mul_X hg] at nd
  refine ⟨g,hg,nd,fun i j => ?_⟩
  obtain ⟨r,t,hu,hv,hw⟩ := p i j
  rw [show R i - C' j = (R i - C' t) - (R r - C' t) + (R r - C' j) by abel]
  exact (common g 1).add_mem ((common g 1).sub_mem (edge i t hu) (edge r t hv)) (edge r j hw)

theorem factor (hd : 2 ≤ D) (low : finrank K J ≤ 3) :
    ∃ g : K[X], ∃ a : ℕ, g ≠ 0 ∧ a ≤ 2 ∧ g.natDegree + a ≤ 2*D ∧
      ∀ i j, R i - C' j ∈ common g a := by
  by_cases small : finrank K (axis J) ≤ 1
  · obtain ⟨g,hg,nd,all⟩ := graph A hd small
    exact ⟨g,1,hg,by decide,nd,all⟩
  obtain ⟨g,hg,t,u⟩ := intersection low (by omega)
  have nd := A.top _ (axis_mem.mp u).2
  rw [natDegree_mul_X (mul_ne_zero hg X_ne_zero),natDegree_mul_X hg] at nd
  refine ⟨g,2,hg,le_rfl,by omega,fun i j => ?_⟩
  rw [← all_common low hg t u,A.diff]
  exact A.tangent i j _ (A.dh _ _)
end M122Low
#print axioms M122Low.path
#print axioms M122Low.short
#print axioms M122Low.graph
#print axioms M122Low.factor

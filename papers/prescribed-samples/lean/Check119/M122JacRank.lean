import Check119.M122JacInput
noncomputable section
namespace M122Jac
open Polynomial Module Finset M122Low LinearMap
variable {K : Type} [Field K] {e : Grid ℕ} {D : ℕ}
    {a b : Idx → K} {h : Grid K[X]} (P : Input D e a b h)
include P

theorem jac_degree (w : Param K e) : (Jac e a b h w).natDegree ≤ 2*D := by
  have h1 : (scale (rows a h) (rows b (flip h)) w.1).natDegree ≤ 2*D := by
    apply (natDegree_sub_le ..).trans
    exact max_le
      (natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_smul_le ..).trans (row_deg P _)))
      (natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_smul_le ..).trans (col_deg P _)))
  apply (natDegree_smul_le ..).trans
  apply (natDegree_add_le ..).trans
  refine max_le h1 (natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
  have t := mem_degreeLT.mp (w.2 i j).property
  have le : (w.2 i j : K[X]).natDegree ≤ e i j := natDegree_le_of_degree_le t.le
  exact (natDegree_mul_le ..).trans ((Nat.add_le_add_left le _).trans (H_degree P _ _))

theorem normalized :
    (∀ w : Param K e, Gjet a b h w = jet 0 (Jac e a b h w)) ∧
    (∀ u : Fin 4 → K, a 0 + a 0 * da u 0 = 1 ∧
      ∀ t, jets a (da u) = jets b ![u 2,u 3,t] ↔ t = db u 2) ∧
    (∀ v : Fin 4 → K, ∃ u, a 1 * da u 1 = v 0 ∧ a 2 * da u 2 = v 1 ∧
      b 0 * db u 0 = v 2 ∧ b 1 * db u 1 = v 3) := by
  refine ⟨fun w => ?_,fun u => ⟨?_,product_iff _ _ P.prod P.nz u⟩,?_⟩
  · rw [jet_identity,P.eq,sub_self]
  · simp [da,P.first]
  · exact absolute _ _ (fun i => prod_ne_zero_iff.mp P.nz i (mem_univ _))
      (fun i => prod_ne_zero_iff.mp (P.prod ▸ P.nz : ∏ j, b j ≠ 0) i (mem_univ _))

variable [CharZero K]
theorem cells :
    Cells D (rows a h) (rows b (flip h)) (range (Jac e a b h)) e h (H a b h) where
  row := P.row
  col := P.col
  diff := H_diff _ _ _
  nz := H_nz P
  dh i j := (P.deg i j).le
  top := by rintro _ ⟨w,rfl⟩;exact jac_degree P w
  tangent i j q dq := hit _ _ P.eq _ i j _ (P.mon i j) (P.deg i j) (H_diff _ _ _ _ _) q dq

theorem rank (hd : 2 ≤ D) (x : Fin (3*D+1) → K) (ix : Function.Injective x)
    (zeros : ∀ i, (delta (rows a h) (rows b (flip h))).eval (x i) = 0) :
    4 ≤ finrank K (range (Jac e a b h)) ∧ finrank K (ker (Jac e a b h)) ≤ 3*D := by
  have n := (Jac e a b h).finrank_range_add_finrank_ker
  rw [dim _ P.row] at n
  have r := rank_at (cells P) hd P.eq P.bad x ix zeros
  exact ⟨r,by omega⟩
end M122Jac
#print axioms M122Jac.jac_degree
#print axioms M122Jac.normalized
#print axioms M122Jac.cells
#print axioms M122Jac.rank

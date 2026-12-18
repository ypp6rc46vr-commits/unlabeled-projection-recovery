import Check119.M122JacCoord
noncomputable section
namespace M122Jac
open Polynomial Module Finset
variable {K : Type} [Field K] {e : Grid ℕ} {D : ℕ}

def scale (R S : Idx → K[X]) (u : Fin 4 → K) :=
  (∑ i, da u i • R i) - ∑ i, db u i • S i

def tangent (e : Grid ℕ) (R S : Idx → K[X]) (H : Grid K[X]) : Param K e →ₗ[K] K[X] where
  toFun v := (2:K) • (scale R S v.1 + ∑ i, ∑ j, H i j * (v.2 i j : K[X]))
  map_add' v w := by
    have a : da (v.1 + w.1) = da v.1 + da w.1 := by
      funext i; fin_cases i <;> simp [da]
    have b : db (v.1 + w.1) = db v.1 + db w.1 := by
      funext i; fin_cases i <;> simp [db];abel
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
      scale,a,b,add_smul,mul_add,Finset.sum_add_distrib,smul_add,smul_sub]
    abel
  map_smul' r v := by
    have a : da (r • v.1) = r • da v.1 := by
      funext i; fin_cases i <;> simp [da]
    have b : db (r • v.1) = r • db v.1 := by
      funext i; fin_cases i <;> simp [db,mul_add,mul_sub]
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul_of_tower,
      scale,a,b,smul_assoc,mul_smul_comm,← Finset.smul_sum,← smul_sub,← smul_add,
      RingHom.id_apply]
    exact smul_comm _ _ _

theorem pick_scale (R S : Idx → K[X]) (eq : ∑ i, R i = ∑ j, S j)
    (i j : Idx) (c : K) :
    ∃ u, scale R S u = c • (R i - S j) := by
  let d := if (0 : Idx) = i then c else 0
  let row := fun i k : Idx => (if k=i then c else 0) - d
  have count (k) : ∑ l, row k l = c - ∑ _ : Idx, d := by
    simp [row,sum_sub_distrib]
  obtain ⟨u,hu,hv⟩ := normal (row i) (row j) (by unfold row d;exact sub_self _)
    ((count i).trans (count j).symm)
  refine ⟨u,?_⟩
  have calc1 (k) (T : Idx → K[X]) :
      ∑ l, row k l • T l = c • T k - d • (∑ l,T l) := by
    simp [row,sub_smul,ite_smul,sum_sub_distrib,smul_sum]
  rw [scale,hu,hv,calc1,calc1,eq,sub_sub_sub_cancel_right,smul_sub]

theorem pick_poly (H : Grid K[X]) (i j : Idx) (q : K[X]) (hq : q ∈ degreeLT K (e i j)) :
    ∃ p : ∀ i j, degreeLT K (e i j), (∑ r, ∑ s, H r s * (p r s : K[X])) = H i j * q := by
  let p := fun r s => if r = i ∧ s = j then q else 0
  have valid (r s) : p r s ∈ degreeLT K (e r s) := by
    unfold p; split
    · next h => rw [h.1,h.2];exact hq
    · exact Submodule.zero_mem _
  refine ⟨fun r s => ⟨p r s,valid r s⟩,?_⟩
  simp [p,ite_and,mul_ite,sum_ite_irrel]

theorem hit [CharZero K] (R S : Idx → K[X]) (eq : ∑ i, R i = ∑ j, S j)
    (H : Grid K[X]) (i j : Idx) (h : K[X]) (mon : h.Monic) (dh : h.natDegree = e i j)
    (diff : R i - S j = H i j * h) (q : K[X]) (dq : q.natDegree ≤ e i j) :
    H i j*q ∈ LinearMap.range (tangent e R S H) := by
  obtain ⟨u,hu⟩ := pick_scale R S eq i j (q.coeff (e i j))
  obtain ⟨p,hp⟩ := pick_poly H i j _ (low_part mon dh q dq)
  have val : tangent e R S H (u,p) = (2:K) • (H i j*q) := by
    change (2:K) • (scale R S u + ∑ r, ∑ s, H r s * (p r s : K[X])) = _
    rw [hu,hp,diff,mul_sub,mul_smul_comm,add_sub_cancel]
  exact (Submodule.smul_mem_iff _ (by norm_num : (2:K) ≠ 0)).mp ⟨(u,p),val⟩
end M122Jac
#print axioms M122Jac.pick_scale
#print axioms M122Jac.pick_poly
#print axioms M122Jac.hit

import Check119.Double122Shift
namespace Double122
noncomputable section
open Finset Equiv
variable {K T E I : Type} [Fintype K] [Fintype T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (A : I → E →ₗ[ℝ] ℝ) (J : Finset I)
def obs (X Y : K → E) := ∑ i ∈ J, D (A i ∘ X) (A i ∘ Y)
theorem obs_nonneg (X Y : K → E) : 0 ≤ obs A J X Y := sum_nonneg fun _ _ => D_nonneg _ _
def ratios (k : ℕ) : Set ℝ := {r | ∃ (X Y : Fin k → E), 0 < D X Y ∧ r = obs A J X Y / D X Y}
def L (k : ℕ) := Real.sqrt (sInf (ratios A J k))
theorem rates_bdd (k : ℕ) : BddBelow (ratios A J k) := by
  refine ⟨0,?_⟩
  rintro _ ⟨X,Y,h,rfl⟩
  exact div_nonneg (obs_nonneg ..) h.le
theorem rates_have [Nontrivial E] {k : ℕ} (hk : 0 < k) : (ratios A J k).Nonempty := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let X := fun _ : Fin k => v
  let Y := fun _ : Fin k => (0:E)
  refine ⟨_,X,Y,?_,rfl⟩
  obtain ⟨g,hg⟩ := opt X Y
  rw [hg,cost]
  simp [X,Y]
  positivity

theorem lower (X Y : K → E) (h : 0 < D X Y) :
    sInf (ratios A J (Fintype.card K)) ≤ obs A J X Y / D X Y := by
  let e := (Fintype.equivFin K).symm
  apply csInf_le (rates_bdd ..)
  refine ⟨X ∘ e,Y ∘ e,by rw [D_index];exact h,?_⟩
  rw [D_index]
  unfold obs
  simp only [← Function.comp_assoc,D_index]

omit [Fintype K] [Fintype T] in
theorem map_join (X : K → E) (U : T → E) (z : E) (i : I) :
    A i ∘ join X U z = join (A i ∘ X) (A i ∘ U) (A i z) := by
  funext a; cases a <;> simp [join]

theorem same (X Y : K → ℝ) :
    D (join X Y 0) (join Y X 0) = 0 := by
  apply le_antisymm _ (D_nonneg ..)
  apply (D_le _ _ (sumComm K K)).trans
  simp [cost,join,Fintype.sum_sum_type]

theorem doubled_rows (S : Finset I) (sub : J ⊆ S) (X Y : K → E) (z : E)
    (hz : ∀ i ∈ S, i ∉ J → A i z = 0) :
    obs A S (join X Y z) (join Y X z) ≤ 2 * obs A J X Y := by
  unfold obs
  rw [← sum_subset sub (fun i hi hj => by rw [map_join,map_join,hz i hi hj,same])]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [map_join,map_join,two_mul]
  exact (D_join ..).trans_eq (by rw [D_symm (A i ∘ Y)])

theorem padded_rows (X Y : K → E) (U : T → E) (z : E) :
    obs A J (join X U z) (join Y U z) ≤ obs A J X Y := by
  apply sum_le_sum
  intro i _
  rw [map_join,map_join]
  exact (D_join ..).trans_eq (by rw [D_self,add_zero])
end
end Double122
#print axioms Double122.lower
#print axioms Double122.doubled_rows
#print axioms Double122.padded_rows

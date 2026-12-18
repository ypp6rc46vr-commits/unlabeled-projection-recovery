import Check119.Axes53Data
import Check119.Ax53Four
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace AxisThree53
open P50 Finset Submodule Module Direct52
open scoped Classical
variable {d : ℕ} {X Y : Fin 7 → Vec d} {g : Fin 3 → Equiv.Perm (Fin 7)}
variable {α : Type} [Fintype α] [DecidableEq α] {x y : Fin 7 → Fin 3 → α} {e : α → Vec d}

variable {u : Fin 3 → Vec d} {z : Fin 3 → ℝ}

theorem Witness.dim (w : Witness X Y g u z) (c : Axes X Y g) :
    finrank ℝ (span ℝ (Set.range u))=3 := by
  have eq : span ℝ (Set.range u) = ⨆ i,plane X Y (g i) := by
    refine le_antisymm (span_le.mpr ?_) (iSup_le ?_)
    · rintro _ ⟨i,rfl⟩
      exact (w.basis i).le.trans (le_iSup (fun j => plane X Y (g j)) i)
        (subset_span (Set.mem_singleton _))
    intro i
    rw [←w.basis];exact span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  rw [eq,c.full]

theorem Witness.only (w : Witness X Y g u z) (c : Axes X Y g) (t : Equiv.Perm (Fin 7))
    (p : finrank ℝ (plane X Y t)=1) : ∃ j,plane X Y (g j) ≤ plane X Y t := by
  by_contra! no
  obtain ⟨V,h⟩ := (plane X Y t).exists_isCompl
  let P : Vec d →ₗ[ℝ] Vec d := h.symm.projection
  have k : LinearMap.ker P = plane X Y t := h.symm.projection_ker
  have m (i) : P (u i)≠0 := by
    intro eq
    apply no i
    rw [←w.basis,←k,span_singleton_le_iff_mem,LinearMap.mem_ker]
    exact eq
  have wide : 2 ≤ finrank ℝ (span ℝ (Set.range (fun i => P (u i)))) := by
    have s := slice (span ℝ (Set.range u)) P
    have b := finrank_mono (show (span ℝ (Set.range u)) ⊓ LinearMap.ker P ≤ plane X Y t from
      inf_le_right.trans k.le)
    rw [w.dim c,Submodule.map_span,←Set.range_comp] at s
    change 2 ≤ finrank ℝ (span ℝ (Set.range (P ∘ u)))
    omega
  obtain ⟨F,gap⟩ := Box53.separate _ (fun i => P (z i • u i)) m wide
    (fun i => ⟨z i,(w.mult i).1,(w.mult i).2,map_smul P _ _⟩)
  apply gap
  exact w.all P t (fun i => LinearMap.mem_ker.mp (k.ge (subset_span (Set.mem_range_self i)))) F
end AxisThree53

namespace Seven53.Case
open P50 Finset Submodule Module Direct52 AxisThree53
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}

theorem limited (c : Case v X Y σ) (g : Fin 3 → P50.Perm 6) (a : Axes X Y g) : False := by
  obtain ⟨u,z,w⟩ := realize a
  let E := IntermediateField.adjoin ℚ (Set.range z)
  have tr : Algebra.trdeg ℚ E ≤ (↑(3:ℕ) : Cardinal) := Q122.trdeg_adjoin ℚ z
  let R := span E (Set.range u)
  letI : FiniteDimensional E R := Module.Finite.span_of_finite E (Set.finite_range u)
  have s : finrank ℝ (realify R)=3 := by unfold realify R;rw [span_span_of_tower,w.dim a]
  have b : finrank E R ≤ finrank ℝ (realify R) := by
    rw [s]
    simpa using finrank_range_le_card (R:=E) u
  let U i := span E (Set.range (diff X Y (σ i)))
  have sub (i) : U i ≤ R := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact w.coef E (fun k => IntermediateField.subset_adjoin _ _ (Set.mem_range_self k)) j (σ i j)
  have l (i) : realify (U i)=line X Y (σ i) := span_span_of_tower E ℝ _
  have zero (i) (x) (h : x ∈ U i) : ∑ j,x j*v (i,j)=0 := by
    have n : x ∈ realify (U i) := subset_span h
    rw [l] at n
    exact c.line_zero i x n
  have p := P50.budget (t:=3) v c.alg E tr R b R le_rfl (by omega) U sub zero
  rw [s] at p
  have hi : (∑ i,rank X Y (σ i)) < d*3+3 := by
    refine lt_of_eq_of_lt (sum_congr rfl ?_) p
    intro i _
    rw [inf_eq_right.mpr (up (sub i)),l];rfl
  let A (j) := univ.filter fun i => line X Y (g j) ≤ line X Y (σ i)
  have cap (j) : (A j).card ≤ d-1 := c.axis_cap _ _ (fun i h => (mem_filter.mp h).2)
  have inc : (univ.filter fun i => rank X Y (σ i)=1) ⊆ univ.biUnion A := by
    intro i hi'
    obtain ⟨j,e⟩ := w.only a (σ i) (mem_filter.mp hi').2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have total := (card_le_card inc).trans ((card_biUnion_le).trans (sum_le_sum (fun i _ => cap i)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  have low := Q122.cost_lb (fun i => rank X Y (σ i)) 1 (fun i => c.pos _)
  dsimp only at low
  have := c.hd
  have := c.m
  omega
end Seven53.Case

import Check119.TriGenericLine
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

namespace TriGeneric119
open MeasureTheory Filter Set
variable {T R C : Type} [Fintype T] [Fintype R] [Fintype C]
  (A : (T → ℝ) →ₗ[ℝ] (C → ℝ) →ₗ[ℝ] (R → ℝ))

theorem ae_generic (v₀ : T → ℝ) (h : Good A v₀) : ∀ᵐ v ∂volume, Good A v := by
  let g := fun z : (T → ℝ) × ℝ => z.1 + z.2 • v₀
  have cont : Continuous g := by unfold g; fun_prop
  have measurable : MeasurableSet {z : (T → ℝ) × ℝ | Good A (z.1 + z.2 • v₀)} :=
    ((isOpen_good A).preimage cont).measurableSet
  have line : ∀ᵐ v : T → ℝ ∂volume, ∀ᵐ s : ℝ ∂volume, Good A (v+s • v₀) :=
    Eventually.of_forall fun v => ae_iff.mpr ((finite_bad_line A v₀ h v).measure_zero _)
  have swap : ∀ᵐ s : ℝ ∂volume, ∀ᵐ v : T → ℝ ∂volume, Good A (v+s • v₀) :=
    (Measure.ae_ae_comm (p:=fun v s => Good A (v+s • v₀)) measurable).mp line
  obtain ⟨s,hs⟩ := swap.exists
  rw [ae_iff,←measure_preimage_add_right volume (s • v₀)]
  exact ae_iff.mp hs

def Typical (s : Set (T → ℝ)) : Prop :=
  ∃ u : Set (T → ℝ), Universal u ∧ (∀ᵐ v ∂volume, v ∈ u) ∧ u ⊆ s

theorem typical (v₀ : T → ℝ) (h : Good A v₀) : Typical {v | Good A v} :=
  ⟨_,generic A v₀ h,ae_generic A v₀ h,Subset.rfl⟩

variable {s t : Set (T → ℝ)}
theorem Typical.mono (h : Typical s) (k : s ⊆ t) : Typical t := by
  obtain ⟨u,a,b,c⟩ := h
  exact ⟨u,a,b,c.trans k⟩

theorem Typical.inter (h : Typical s) (k : Typical t) : Typical (s ∩ t) := by
  obtain ⟨u,a,b,c⟩ := h
  obtain ⟨v,p,q,r⟩ := k
  exact ⟨u ∩ v,a.inter p,b.and q,inter_subset_inter c r⟩

theorem Typical.iInter {I : Type} [Finite I] {s : I → Set (T → ℝ)}
    (h : ∀ i, Typical (s i)) : Typical (⋂ i, s i) := by
  choose u a b c using h
  exact ⟨⋂ i, u i,Universal.iInter a,(ae_all_iff.mpr b).mono fun _ h' => mem_iInter.mpr h',
    iInter_mono c⟩

theorem Typical.ae (h : Typical s) : ∀ᵐ v ∂volume, v ∈ s := by
  obtain ⟨_,_,b,c⟩ := h
  exact b.mono fun _ x => c x

theorem Typical.dense (h : Typical s) : Dense s := by
  obtain ⟨_,a,_,c⟩ := h
  exact a.2.mono c

theorem Typical.exists (h : Typical s) : ∃ v, v ∈ s := h.dense.nonempty

theorem Typical.univ : Typical (Set.univ : Set (T → ℝ)) :=
  ⟨_,⟨isOpen_univ,dense_univ⟩,Eventually.of_forall (fun _ => mem_univ _),Subset.rfl⟩
end TriGeneric119
#print axioms TriGeneric119.ae_generic
#print axioms TriGeneric119.typical
#print axioms TriGeneric119.Typical.mono
#print axioms TriGeneric119.Typical.inter
#print axioms TriGeneric119.Typical.iInter
#print axioms TriGeneric119.Typical.ae
#print axioms TriGeneric119.Typical.dense
#print axioms TriGeneric119.Typical.exists
#print axioms TriGeneric119.Typical.univ

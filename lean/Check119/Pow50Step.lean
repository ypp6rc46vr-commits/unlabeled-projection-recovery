import Check119.Flag50Model
import Check119.Double122Iter
noncomputable section
namespace Pow50
open Finset Double122
open P50 (Same)
variable {I K T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem along [Fintype K] (W : K → E) (v : E) (hv : v ≠ 0) :
    ∃ t : ℝ, ∀ i j, W i ≠ W j + t • v := by
  classical
  have inf : (Set.range (fun t : ℝ => t • v)).Infinite :=
    Set.infinite_range_of_injective (smul_left_injective ℝ hv)
  obtain ⟨_,⟨t,rfl⟩,h⟩ := inf.exists_notMem_finset
    (univ.image (fun p : K × K => W p.1 - W p.2))
  refine ⟨t,fun i j e => h (mem_image.mpr ⟨(i,j),mem_univ _,?_⟩)⟩
  change W i - W j = t • v
  rw [e,add_sub_cancel_left]

omit [NormedSpace ℝ E] in
theorem distinct (X Y : K → E) (x : Function.Injective X) (y : Function.Injective Y)
    (off : ∀ i j,X i ≠ Y j) (z : E)
    (gap : ∀ i j,Sum.elim X Y i ≠ Sum.elim X Y j + z) :
    Function.Injective (join X Y z) ∧ Function.Injective (join Y X z) ∧
      ∀ i j,join X Y z i ≠ join Y X z j := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (x h)
    · exact (gap (.inl i) (.inr j) h).elim
    · exact (gap (.inl j) (.inr i) h.symm).elim
    · exact congrArg Sum.inr (y (add_right_cancel h))
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (y h)
    · exact (gap (.inr i) (.inl j) h).elim
    · exact (gap (.inr j) (.inl i) h.symm).elim
    · exact congrArg Sum.inr (x (add_right_cancel h))
  · rintro (i|i) (j|j) h
    · exact off i j h
    · exact gap (.inl i) (.inl j) h
    · exact gap (.inr j) (.inr i) h.symm
    · exact off j i (add_right_cancel h.symm)

theorem shift (X Y : K → E) (z : E) (f : E →ₗ[ℝ] ℝ)
    (ok : f z = 0 ∨ Same (f ∘ X) (f ∘ Y)) :
    Same (f ∘ join X Y z) (f ∘ join Y X z) := by
  rcases ok with hz | ⟨p,hp⟩
  · refine ⟨Equiv.sumComm K K,?_⟩
    rintro (i|i) <;> simp [join,hz]
  · refine ⟨Equiv.sumCongr p p.symm,?_⟩
    rintro (i|i)
    · exact hp i
    · have hi : f (X (p.symm i)) = f (Y i) := by simpa using hp (p.symm i)
      simp [join,hi]

theorem reindex {F : Type} (e : T ≃ K) {X Y : K → F} (h : Same X Y) :
    Same (X ∘ e) (Y ∘ e) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨(e.trans p).trans e.symm,fun i => by simp [hp]⟩
end Pow50
#print axioms Pow50.along
#print axioms Pow50.distinct
#print axioms Pow50.shift
#print axioms Pow50.reindex

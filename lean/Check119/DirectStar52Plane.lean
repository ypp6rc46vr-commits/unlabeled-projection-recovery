import Check119.DirectStar52Box
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
namespace DirectStar52
open P50 Finset Submodule Module
noncomputable section
open scoped Classical
variable {q d : ℕ}
variable {n : ℕ} (w : Vert q → Vec d) (e : Fin n ≃ Face q)

def label (j : Fin q) (b : Bool) : Vert q := if b then .inl j else .inr j

def fiber (j : Fin q) := span ℝ (Set.range (w ∘ label j))

theorem fiber_a (j : Fin q) : w (.inl j) ∈ fiber w j :=
  subset_span (Set.mem_range_self (f:=w ∘ label j) true)

theorem fiber_b (j : Fin q) : w (.inr j) ∈ fiber w j :=
  subset_span (Set.mem_range_self (f:=w ∘ label j) false)

theorem two (li : LinearIndependent ℝ w) (j : Fin q) : finrank ℝ (fiber w j)=2 := by
  have inj : Function.Injective (label j) := by intro x y;cases x <;> cases y <;> simp [label]
  rw [fiber,finrank_span_eq_card (li.comp (label j) inj),Fintype.card_bool]

def perm (i j : Fin q) : Equiv.Perm (Fin n) := e.trans ((pairing i j).trans e.symm)

theorem perm_apply (i j : Fin q) (a : Fin n) : e (perm e i j a)=pairing i j (e a) :=
  e.apply_symm_apply _

theorem gain (hq : 2≤q) (j : Fin q) (A : Submodule ℝ (Vec d))
    (sub : ∀ s,X w s-Y w (pairing j j s) ∈ A) : fiber w j ≤ A := by
  obtain ⟨k,ne⟩ : ∃ k : Fin q,k≠j := by
    obtain ⟨k,l,diff⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card (Fin q) by simpa)
    by_cases h : k=j
    · exact ⟨l,h ▸ diff.symm⟩
    exact ⟨k,h⟩
  let a : Face q := ⟨{k},by simp⟩
  let b : Face q := ⟨{j},by simp⟩
  have sa := sub a
  have sb := sub b
  unfold X Y at sa sb
  rw [applied] at sa sb
  have x : -w (.inl j) ∈ A := by
    simpa [go,flip,a,ne,ne.symm,card_pair ne.symm,sum_insert] using sa
  have y : w (.inl j)-w (.inr j) ∈ A := by simpa [go,b] using sb
  have xa := A.neg_mem_iff.mp x
  have xb : w (.inr j) ∈ A := by simpa using A.sub_mem xa y
  apply span_le.mpr
  rintro _ ⟨z,rfl⟩
  cases z
  · exact xb
  exact xa

theorem plane (hq : 2≤q) (j : Fin q) :
    Direct52.plane (X w ∘ e) (Y w ∘ e) (perm e j j)=fiber w j := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    simp only [Function.comp_apply,perm_apply]
    exact step_mem w _ _ _ _ (fiber_a w j) (fiber_b w j)
  apply gain w hq j
  intro s
  obtain ⟨a,rfl⟩ := e.surjective s
  rw [←perm_apply]
  exact subset_span (Set.mem_range_self (f:=fun i => X w (e i)-Y w (e (perm e j j i))) a)

theorem join : (⨆ j,fiber w j)=span ℝ (Set.range w) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    exact span_mono (Set.range_comp_subset_range _ _)
  apply span_le.mpr
  rintro _ ⟨j|j,rfl⟩
  · exact (le_iSup (fiber w) j) (fiber_a w j)
  exact (le_iSup (fiber w) j) (fiber_b w j)

theorem cover (a b : Face q) : X w a-Y w b ∈ ⨆ j,fiber w j := by
  rw [join]
  let A := span ℝ (Set.range w)
  have u (f : Fin q → Vert q) (s : Finset (Fin q)) : ∑ i ∈ s,w (f i) ∈ A :=
    A.sum_mem fun _ _ => subset_span (Set.mem_range_self _)
  apply A.sub_mem
  · unfold X;split
    · exact u Sum.inl _
    exact u Sum.inr _
  unfold Y;split
  · exact u Sum.inr _
  exact u Sum.inl _

end
end DirectStar52
#print axioms DirectStar52.fiber_a
#print axioms DirectStar52.fiber_b
#print axioms DirectStar52.two
#print axioms DirectStar52.perm_apply
#print axioms DirectStar52.gain
#print axioms DirectStar52.plane
#print axioms DirectStar52.join
#print axioms DirectStar52.cover

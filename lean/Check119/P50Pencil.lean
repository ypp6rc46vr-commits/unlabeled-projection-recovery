import Check119.Q122TwoRows
import Check119.P50Match
namespace P50
open Two122 Module Submodule Set
variable {d : ℕ}
theorem twoSpan (Z : Fin 5 → Vec d) (nz : ∀ i,Z i≠0)
    (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2) (b : Fin 5) (nb : ¬ Ray (Z b) (Z 0)) :
    ∀ i,Z i ∈ span ℝ ({Z 0,Z b} : Set (Vec d)) := by
  have lt : span ℝ {Z 0} < span ℝ ({Z 0,Z b} : Set (Vec d)) := by
    refine lt_iff_le_not_ge.mpr ⟨span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)),?_⟩
    intro e
    exact nb ((ray_mem (nz _)).mpr (e (subset_span (by simp))))
  have dim := finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton (nz _)] at dim
  have sub : span ℝ ({Z 0,Z b} : Set (Vec d)) ≤ span ℝ (Set.range Z) :=
    span_mono (Set.insert_subset_iff.mpr ⟨Set.mem_range_self _,Set.singleton_subset_iff.mpr (Set.mem_range_self _)⟩)
  rw [eq_of_le_of_finrank_le sub (by omega)]
  exact fun i => subset_span (Set.mem_range_self _)

theorem rays {Z : Fin 5 → Vec d} (nz : ∀ i,Z i≠0)
    (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2) :
    ∃ (u v : Vec d) (K : IntermediateField ℚ ℝ), u≠0 ∧ Algebra.trdeg ℚ K ≤ ((2:ℕ):Cardinal) ∧
     ∀ i, ∃ a b : ℝ, a ∈ K ∧ b ∈ K ∧ Ray (Z i) (a • u+b • v) := by
  classical
  obtain ⟨L,hL⟩ := Q122.rational_field
  have l : Algebra.trdeg ℚ L ≤ ((2:ℕ):Cardinal) := hL.trans (by norm_num)
  by_cases hb : ∀ i,Ray (Z i) (Z 0)
  · exact ⟨Z 0,Z 0,L,nz _,l,fun i => ⟨1,0,L.one_mem,L.zero_mem,by simpa using hb i⟩⟩
  obtain ⟨b,nb⟩ := not_forall.mp hb
  have cover := twoSpan Z nz le b nb
  by_cases hc : ∀ i,Ray (Z i) (Z 0) ∨ Ray (Z i) (Z b)
  · refine ⟨Z 0,Z b,L,nz _,l,fun i => ?_⟩
    rcases hc i with h|h
    · exact ⟨1,0,L.one_mem,L.zero_mem,by simpa using h⟩
    exact ⟨0,1,L.zero_mem,L.one_mem,by simpa using h⟩
  obtain ⟨c,hc⟩ := not_forall.mp hc
  obtain ⟨ca,cb⟩ := not_or.mp hc
  obtain ⟨a,ha,q⟩ := slope (cover c) ca cb (nz _)
  let v := a • Z b
  let T : Finset (Fin 5) := {0,b,c}
  have tb : (0 : Fin 5)≠b := by rintro rfl;exact nb (refl _)
  have tc : (0 : Fin 5)≠c := by rintro rfl;exact ca (refl _)
  have bc : b≠c := by rintro rfl;exact cb (refl _)
  have size : Fintype.card (↥(Tᶜ) : Type) = 2 := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin];simp [T,tb,tc,bc]
  have aux (i) : ∃ t : ℝ, Ray (Z i) (Z 0) ∨ Ray (Z i) (Z b) ∨ Ray (Z i) (Z 0+t • v) := by
    by_cases e : Ray (Z i) (Z 0)
    · exact ⟨0,Or.inl e⟩
    by_cases f : Ray (Z i) (Z b)
    · exact ⟨0,Or.inr (Or.inl f)⟩
    obtain ⟨w,_,h⟩ := slope (cover i) e f (nz _)
    exact ⟨w/a,Or.inr (Or.inr (by unfold v;rw [smul_smul,div_mul_cancel₀ _ ha];exact h))⟩
  choose t ht using aux
  let y := fun i : ↥(Tᶜ) => t i
  let K := IntermediateField.adjoin ℚ (range y)
  refine ⟨Z 0,v,K,nz _,by simpa only [size] using Q122.trdeg_adjoin ℚ y,fun i => ?_⟩
  by_cases e : Ray (Z i) (Z 0)
  · exact ⟨1,0,K.one_mem,K.zero_mem,by simpa using e⟩
  by_cases f : Ray (Z i) (Z b)
  · obtain ⟨p,hp,w⟩ := f
    refine ⟨0,1,K.zero_mem,K.one_mem,?_⟩
    simp only [zero_smul,zero_add,one_smul]
    exact ⟨p/a,div_ne_zero hp ha,by unfold v;rw [smul_smul,div_mul_cancel₀ _ ha,w]⟩
  by_cases eq : i=c
  · subst i;exact ⟨1,1,K.one_mem,K.one_mem,by simpa [v] using q⟩
  have hi : i ∈ Tᶜ := by
    have u : i≠0 := by rintro rfl;exact e (refl _)
    have w : i≠b := by rintro rfl;exact f (refl _)
    simp [T,u,w,eq]
  exact ⟨1,t i,K.one_mem,IntermediateField.subset_adjoin ℚ _ ⟨⟨i,hi⟩,rfl⟩,
    by simpa using (((ht i).resolve_left e).resolve_left f)⟩
end P50

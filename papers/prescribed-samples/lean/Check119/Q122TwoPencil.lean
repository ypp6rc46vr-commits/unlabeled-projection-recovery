import Check119.Q122Cube
import Check119.Q122ParamNorm
namespace Two122
open Cube122 Module Submodule
noncomputable section
variable {E : Type} [AddCommGroup E] [Module ℝ E]
def Ray (z u : E) := ∃ a : ℝ,a≠0 ∧ z=a • u

theorem refl (z : E) : Ray z z := ⟨1,one_ne_zero,by simp⟩

theorem ray_mem {z u : E} (nz : z ≠ 0) : Ray z u ↔ z ∈ span ℝ {u} := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨a,_,e⟩;exact ⟨a,e.symm⟩
  rintro ⟨a,e⟩
  exact ⟨a,by rintro rfl;simp [nz.symm] at e,e.symm⟩

theorem slope {u v z : E} (h : z ∈ span ℝ ({u,v} : Set E)) (a : ¬ Ray z u)
    (b : ¬ Ray z v) (nz : z ≠ 0) : ∃ t : ℝ,t≠0 ∧ Ray z (u+t • v) := by
  obtain ⟨x,y,e⟩ := mem_span_pair.mp h
  have hx : x≠0 := by
    rintro rfl
    rw [zero_smul,zero_add] at e
    exact b ((ray_mem nz).mpr (mem_span_singleton.mpr ⟨_,e⟩))
  have hy : y≠0 := by
    rintro rfl
    rw [zero_smul,add_zero] at e
    exact a ((ray_mem nz).mpr (mem_span_singleton.mpr ⟨_,e⟩))
  exact ⟨y/x,div_ne_zero hy hx,x,hx,by rw [smul_add,smul_smul,mul_div_cancel₀ _ hx,e]⟩

theorem twoSpan [FiniteDimensional ℝ E] (Z : S → E) (nz : ∀ i,Z i≠0)
    (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2) (b : S) (nb : ¬ Ray (Z b) (Z 0)) :
    ∀ i,Z i ∈ span ℝ ({Z 0,Z b} : Set E) := by
  have lt : span ℝ {Z 0} < span ℝ ({Z 0,Z b} : Set E) := by
    refine lt_iff_le_not_ge.mpr ⟨span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)),?_⟩
    intro e
    exact nb ((ray_mem (nz _)).mpr (e (subset_span (by simp))))
  have dim := finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton (nz _)] at dim
  have sub : span ℝ ({Z 0,Z b} : Set E) ≤ span ℝ (Set.range Z) :=
    span_mono (Set.insert_subset_iff.mpr ⟨Set.mem_range_self _,Set.singleton_subset_iff.mpr (Set.mem_range_self _)⟩)
  rw [eq_of_le_of_finrank_le sub (by omega)]
  exact fun i => subset_span (Set.mem_range_self _)

theorem fourth {b c : S} (nb : b≠0) (nc : c≠0) (bc : b≠c) :
    ∃ j : S,∀ i : S,i=0 ∨ i=b ∨ i=c ∨ i=j := by
  let T : Finset S := {0,b,c}
  have t : T.card=3 := by simp [T,Ne.symm nb,Ne.symm nc,bc]
  have q : Tᶜ.card=1 := by rw [Finset.card_compl,t,Fintype.card_fin]
  obtain ⟨j,h⟩ := Finset.card_eq_one.mp q
  refine ⟨j,fun i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [T,or_assoc] using Or.inl (b:=i=j) hi
  exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp (h ▸ Finset.mem_compl.mpr hi))))

theorem pencil [FiniteDimensional ℝ E] (Z : S → E) (nz : ∀ i,Z i≠0)
    (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2) :
    ∃ u v : E,∃ t : ℝ,u≠0 ∧ ∀ i,
      Ray (Z i) u ∨ Ray (Z i) v ∨ Ray (Z i) (u+v) ∨ Ray (Z i) (u+t • v) := by
  by_cases hb : ∀ i,Ray (Z i) (Z 0)
  · exact ⟨Z 0,Z 0,0,nz _,fun i => Or.inl (hb i)⟩
  obtain ⟨b,nb⟩ := not_forall.mp hb
  have cover := twoSpan Z nz le b nb
  by_cases hc : ∀ i,Ray (Z i) (Z 0) ∨ Ray (Z i) (Z b)
  · exact ⟨Z 0,Z b,0,nz _,fun i => (hc i).imp_right (fun h => Or.inl h)⟩
  obtain ⟨c,hc⟩ := not_forall.mp hc
  have cn := not_or.mp hc
  obtain ⟨a,ha,q⟩ := slope (cover c) cn.1 cn.2 (nz _)
  obtain ⟨j,hj⟩ := fourth (b:=b) (c:=c)
    (by rintro rfl;exact nb (refl _)) (by rintro rfl;exact cn.1 (refl _))
    (by rintro rfl;exact cn.2 (refl _))
  let v := a • Z b
  have core : Ray (Z b) v := ⟨a⁻¹,inv_ne_zero ha,by simp [v,inv_smul_smul₀ ha]⟩
  have rem : ∃ t : ℝ,Ray (Z j) (Z 0) ∨ Ray (Z j) v ∨ Ray (Z j) (Z 0+t • v) := by
    by_cases e : Ray (Z j) (Z 0)
    · exact ⟨0,Or.inl e⟩
    by_cases f : Ray (Z j) (Z b)
    · obtain ⟨p,hp,eq⟩ := f
      exact ⟨0,Or.inr (Or.inl ⟨p/a,div_ne_zero hp ha,by unfold v;rw [smul_smul,div_mul_cancel₀ _ ha,eq]⟩)⟩
    obtain ⟨w,_,h⟩ := slope (cover j) e f (nz _)
    exact ⟨w/a,Or.inr (Or.inr (by unfold v;rw [smul_smul,div_mul_cancel₀ _ ha];exact h))⟩
  obtain ⟨t,ht⟩ := rem
  refine ⟨Z 0,v,t,nz _,fun i => ?_⟩
  rcases hj i with h|h|h|h
  · rw [h];exact Or.inl (refl _)
  · rw [h];exact Or.inr (Or.inl core)
  · rw [h];exact Or.inr (Or.inr (Or.inl q))
  rw [h]
  exact ht.imp_right (fun f => f.imp_right Or.inr)
end
end Two122
#print axioms Two122.pencil

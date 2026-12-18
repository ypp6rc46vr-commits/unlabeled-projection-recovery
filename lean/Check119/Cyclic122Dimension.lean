import Check119.Cyclic122Generic
noncomputable section
namespace Cyclic122
open Finset MeasureTheory
open scoped Classical
variable {P : Finset ℝ → Prop} {n D k m : ℕ}
def Projects (P : Finset ℝ → Prop) (n : ℕ) :=
  ∃ U : Set (Fin n → ℝ),IsOpen U ∧ U.Nonempty ∧
    ∀ x ∈ U,Function.Injective x ∧ ∃ T,P T ∧ nodes x ⊆ T

def Independent (P : Finset ℝ → Prop) (n : ℕ) :=
  ∃ x : Fin n → ℝ,AlgebraicIndependent ℚ x ∧ ∃ T,P T ∧ nodes x ⊆ T

theorem projects (h : ∀ S : Finset ℝ,S.card=n → ∃ T,P T ∧ S ⊆ T) : Projects P n := by
  let U : Set (Fin n → ℝ) := ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Fin n → ℝ | x i ≠ x j}
  have iff (x : Fin n → ℝ) : x ∈ U ↔ Function.Injective x := by
    simp only [U,Set.mem_iInter,Set.mem_setOf_eq]
    exact ⟨fun t i j e => by_contra fun ne => t i j ne e,fun t _ _ ne => t.ne ne⟩
  obtain ⟨x,hx⟩ := (Slope50.ae_independent ℚ (Fin n)).exists
  refine ⟨U,?_,⟨x,(iff x).mpr hx.injective⟩,fun y hy => ⟨(iff y).mp hy,h (nodes y) ?_⟩⟩
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  rw [nodes,card_image_of_injective _ ((iff y).mp hy),card_univ,Fintype.card_fin]

theorem independent (h : Projects P n) : Independent P n := by
  obtain ⟨U,a,b,c⟩ := h
  have dense := volume.dense_of_ae (Slope50.ae_independent ℚ (Fin n))
  obtain ⟨x,hx,g⟩ := dense.inter_open_nonempty U a b
  exact ⟨x,g,(c x hx).2⟩

theorem dimension_bad (hd : 2 ≤ D) (a : 2*D+2 ≤ m) (b : m ≤ 4*D) :
    Projects (Bad D m) (2*D+2) ∧ Independent (Bad D m) (2*D+2) := by
  have e := projects (P:=Bad D m) (n:=2*D+2) (fun _ => extend_bad hd a b)
  exact ⟨e,independent e⟩

def Critical (D k : ℕ) (T : Finset ℝ) := Forced D k T ∧ Covered (lim D k) T

theorem dimension_critical (hd : 2 ≤ D) (hk : 1 ≤ k) (h : k < D) :
    Projects (Critical D k) (2*lim D k+1) ∧ Independent (Critical D k) (2*lim D k+1) ∧
    (∀ n,Projects (Critical D k) n → n ≤ 2*lim D k+1) ∧
    (∀ n,Independent (Critical D k) n → n ≤ 2*lim D k+1) := by
  have a : Projects (Critical D k) (2*lim D k+1) := by
    apply projects
    intro S hs
    obtain ⟨T,f,g,t⟩ := extend_forced hd hk h hs
    exact ⟨T,⟨f,g⟩,t⟩
  have b (n) (e : Independent (Critical D k) n) : n ≤ 2*lim D k+1 := by
    obtain ⟨x,hx,T,t,u⟩ := e
    have z := covered_rank t.2 (free_of_independent hx) u
    rwa [nodes,card_image_of_injective _ hx.injective,card_univ,Fintype.card_fin] at z
  exact ⟨a,independent a,fun n h => b n (independent h),b⟩

theorem critical_cover {T : Finset ℝ} (h : k < D)
    (c : T.card=cutoff D k) (w : Certificate D k T) : Covered (lim D k) T := by
  obtain ⟨l,s,_,U,t,z,q⟩ := w
  rw [cutoff,if_neg h.ne] at c
  have i := card_le_card t
  have e := eq_of_subset_of_card_le t (by omega)
  rwa [←e,show lim D k=l by omega]
end Cyclic122
#print axioms Cyclic122.projects
#print axioms Cyclic122.independent
#print axioms Cyclic122.dimension_bad
#print axioms Cyclic122.dimension_critical
#print axioms Cyclic122.critical_cover

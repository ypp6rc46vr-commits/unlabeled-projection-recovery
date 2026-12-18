import Check119.DirectStar52Plane
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
namespace DirectStar52
open P50 Finset Submodule Module
noncomputable section
open scoped Classical
variable {q d : ℕ}
variable {I : Type} {n : ℕ} (w : Vert q → Vec d)

theorem inject_x (li : LinearIndependent ℝ w) : Function.Injective (X w) := by
  intro s t e
  unfold X at e
  split_ifs at e
  · exact Subtype.ext (Finset.map_injective _ (eq_face w li s t .inl .inl e).2)
  · exact (disjoint_faces s t (eq_face w li s t .inl .inr e).2).elim
  · exact (disjoint_faces t s (eq_face w li s t .inr .inl e).2.symm).elim
  exact Subtype.ext (Finset.map_injective _ (eq_face w li s t .inr .inr e).2)

theorem inject_y (li : LinearIndependent ℝ w) : Function.Injective (Y w) := by
  intro s t e
  unfold Y at e
  split_ifs at e
  · exact Subtype.ext (Finset.map_injective _ (eq_face w li s t .inr .inr e).2)
  · exact (disjoint_faces t s (eq_face w li s t .inr .inl e).2.symm).elim
  · exact (disjoint_faces s t (eq_face w li s t .inl .inr e).2).elim
  exact Subtype.ext (Finset.map_injective _ (eq_face w li s t .inl .inl e).2)

theorem matched (e : Fin n ≃ Face q) (f : Vec d →ₗ[ℝ] ℝ)
    (p : (∀ z,f (w z)=1) ∨ ∃ i j,f (w (.inl i))=0 ∧ f (w (.inr j))=0) :
    Same (fun a => f (X w (e a))) (fun a => f (Y w (e a))) := by
  rcases p with h|⟨i,j,ha,b⟩
  · refine ⟨Equiv.refl _,fun a => ?_⟩
    simp only [Equiv.refl_apply,X,Y]
    split <;> simp [map_sum,h]
  refine ⟨perm e i j,fun a => ?_⟩
  simp only [perm_apply]
  have m := step_mem w i j (e a) (LinearMap.ker f) (LinearMap.mem_ker.mpr ha)
    (LinearMap.mem_ker.mpr b)
  exact sub_eq_zero.mp ((map_sub f _ _).symm.trans (LinearMap.mem_ker.mp m))

theorem config (hq : 2≤q) (v : I × Fin d → ℝ) (e : Fin n ≃ Face q)
    (li : LinearIndependent ℝ w)
    (p : ∀ r,let f := Pow50.row v r
             (∀ z,f (w z)=1) ∨ ∃ i j,f (w (.inl i))=0 ∧ f (w (.inr j))=0) :
    Direct52.Config v (X w ∘ e) (Y w ∘ e) (fun i => perm e i i) where
  off i j := off w li (e i) (e j)
  agree i := matched w e (Pow50.row v i) (p i)
  two j := by rw [plane w e hq];exact two w li _
  full := by
    rw [iSup_congr (plane w e hq),join]
    rw [finrank_span_eq_card li]
    simp [Vert,two_mul]
  covers i k := by
    simp only [plane w e hq]
    exact cover w (e i) (e k)

theorem attained (hq : 2 ≤ q) (hd : 2*q≤d) (v : Fin (q*(d-1)+1) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) :
    ∃ (X Y : Fin (2^q-1) → Vec d) (g : Fin q → Equiv.Perm (Fin (2^q-1))),
      Function.Injective X ∧ Function.Injective Y ∧ Direct52.Config v X Y g := by
  letI : NeZero q := ⟨by omega⟩
  let h : Rows q d ≃ Fin (q*(d-1)+1) := Fintype.equivFinOfCardEq (card (by omega))
  let f := h.prodCongr (Equiv.refl (Fin d))
  obtain ⟨u,li,last,rest⟩ := actual hq hd (v ∘ f) (alg.comp f f.injective)
  let e : Fin (2^q-1) ≃ Face q := (Fintype.equivFinOfCardEq face_card).symm
  have norm (z : Vert q) (i : Rows q d) :
      Pow50.row v (h i) (u z) = ∑ k,u z k * (v ∘ f) (i,k) := by
    change (∑ k,v (h i,k) * u z k) = ∑ k,u z k * v (h i,k)
    exact sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨_,_,_,(inject_x u li).comp e.injective,(inject_y u li).comp e.injective,
    config u hq v e li ?_⟩
  intro r
  obtain ⟨i,rfl⟩ := h.surjective r
  dsimp only
  rcases i with _ | ⟨i,j⟩
  · exact .inl fun z => (norm z _).trans (last z)
  exact .inr ⟨i,(if j=none then i+1 else i),(norm _ _).trans (rest i j).1,
    (norm _ _).trans (rest i j).2⟩

theorem realize (hq : 3 ≤ q) (hd : 2*q≤d) (v : Fin (q*(d-1)+1) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) : Direct52.Admits q v := by
  obtain ⟨A,B,g,_,_,ok⟩ := attained (by omega : 2≤q) hd v alg
  have lo : 1 < (2:ℕ)^q := one_lt_pow₀ (by decide) (by omega)
  refine ⟨2^q-1,by omega,?_,A,B,g,ok⟩
  rw [pow_succ];omega

end
end DirectStar52
#print axioms DirectStar52.inject_x
#print axioms DirectStar52.inject_y
#print axioms DirectStar52.matched
#print axioms DirectStar52.config
#print axioms DirectStar52.attained
#print axioms DirectStar52.realize

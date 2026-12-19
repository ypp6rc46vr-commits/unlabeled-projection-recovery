import Check119.Q122Probe
namespace Q122Latin
open Tri119 Q122Count Matrix Finset MvPolynomial

theorem nonsingular (v : T → ℝ) (hv : AlgebraicIndependent ℚ v) (s : Tab)
    (h : s = tab0 ∨ s = tab1 ∨ s = tab2 ∨ s = tab3) (z : R → ℝ)
    (hz : ∀ i a, test s v z i a = 0) : z = 0 := by
  have good : ((mat s).map (aeval probe)).det ≠ 0 := by
    intro e
    obtain ⟨w,ne,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    have t (i a) : test s probe w i a = 0 := by rw [←apply_mat];exact congrFun k (i,a)
    apply ne
    rcases h with rfl|rfl|rfl|rfl
    · exact trial0 w t
    · exact trial1 w t
    · exact trial2 w t
    · exact trial3 w t
  by_contra ne
  apply invertibleAt v hv _ probe good
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨z,ne,funext (fun k => (apply_mat s v z k.1 k.2).trans (hz _ _))⟩

theorem clash (v : T → ℝ) (hv : AlgebraicIndependent ℚ v) (s : Tab)
    (h : s = tab0 ∨ s = tab1 ∨ s = tab2 ∨ s = tab3)
    (X Y : H → Fin 2 → ℝ)
    (eq : ∀ i a, proj v (X a) i = proj v (Y (s i a)) i) : X 0 = Y 0 := by
  let z : R → ℝ := fun k =>
    ![X k.1 0 - Y 0 0,X k.1 1 - Y 0 1,Y k.1 0 - Y 0 0,Y k.1 1 - Y 0 1] k.2
  have h0 := nonsingular v hv s h z (by
    intro i a
    unfold test
    split
    · exact sub_self _
    split
    · exact sub_self _
    change v (i,0)*(X a 0 - Y 0 0 - (Y (s i a) 0 - Y 0 0)) +
      v (i,1)*(X a 1 - Y 0 1 - (Y (s i a) 1 - Y 0 1)) = 0
    have r := eq i a
    simp only [proj,Fin.sum_univ_two,smul_eq_mul] at r
    linear_combination r)
  funext i;fin_cases i
  · exact sub_eq_zero.mp (show X 0 0 - Y 0 0 = 0 from congrFun h0 (0,0))
  · exact sub_eq_zero.mp (show X 0 1 - Y 0 1 = 0 from congrFun h0 (0,1))

theorem plane (v : T → ℝ) (hv : AlgebraicIndependent ℚ v)
    (X Y : H → Fin 2 → ℝ)
    (h : ∀ i, ∃ σ : Equiv.Perm H, ∀ a, proj v (X a) i = proj v (Y (σ a)) i) :
    ∃ σ : Equiv.Perm H, ∀ a, X a = Y (σ a) := by
  choose f hf using h
  by_contra bad
  obtain ⟨off,_,_,_,m⟩ := necessary v X Y f le_rfl (by decide) (spark_of_independent _ hv) hf bad
  have b (a : H) : Function.Bijective (fun i => f i a) := by
    apply Finite.surjective_iff_bijective.mp
    intro j
    obtain ⟨i,e⟩ := card_pos.mp (m a j).1
    exact ⟨i,(mem_filter.mp e).2⟩
  let p := Equiv.ofBijective _ (b 0)
  let q := p.trans (f 0).symm
  let s : Tab := fun i a => p.symm (f i (q a))
  have q0 : q 0 = 0 := (f 0).symm_apply_apply _
  have l := latin s (fun i => p.symm.injective.comp ((f i).injective.comp q.injective))
    (fun j => p.symm.injective.comp (b (q j)).1)
    (fun i => by unfold s;rw [q0];exact p.symm_apply_apply i)
    (fun j => by simp [s,q])
  exact off (q 0) (p 0) (clash v hv s l (X ∘ q) (Y ∘ p) (by
    intro i a;simp only [Function.comp_apply,s,p.apply_symm_apply];exact hf i (q a)))
end Q122Latin
#print axioms Q122Latin.plane

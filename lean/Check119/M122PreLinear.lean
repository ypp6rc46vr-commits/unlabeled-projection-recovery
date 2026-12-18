import Check119.M122PreUpper
import Check119.M122PrePlane
noncomputable section
namespace M122Plane
open Tri119 Q122Latin Q122Count Finset
theorem spark_ray (x : H → ℝ) (hx : Function.Injective x) : Spark (ray x) := by
  intro s hs w hw k
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp hs
  have a := hw i hi
  have b := hw j hj
  simp [proj,ray,Fin.sum_univ_two] at a b
  have wt : w 1 = 0 := by
    apply (mul_eq_zero.mp (show (x i-x j)*w 1=0 by rw [sub_mul];linarith)).resolve_left
    exact sub_ne_zero.mpr (hx.ne ne)
  rw [wt,mul_zero,add_zero] at a
  fin_cases k
  · exact a
  · exact wt

-- Reuse the reduced Latin-square labelling of Q122Plane with the new affine probe.
theorem clash (v : H → ℝ) (hv : AlgebraicIndependent ℚ v) (s : Tab)
    (h : s = tab0 ∨ s = tab1 ∨ s = tab2 ∨ s = tab3)
    (X Y : H → Fin 2 → ℝ)
    (eq : ∀ i a, proj (ray v) (X a) i = proj (ray v) (Y (s i a)) i) : X 0 = Y 0 := by
  let z : R → ℝ := fun k =>
    ![X k.1 0 - Y 0 0,X k.1 1 - Y 0 1,Y k.1 0 - Y 0 0,Y k.1 1 - Y 0 1] k.2
  have h0 := M122Plane.nonsingular v hv s h z (by
    intro i a
    unfold Q122Latin.test
    split
    · exact sub_self _
    split
    · exact sub_self _
    change ray v (i,0)*(X a 0 - Y 0 0 - (Y (s i a) 0 - Y 0 0)) +
      ray v (i,1)*(X a 1 - Y 0 1 - (Y (s i a) 1 - Y 0 1)) = 0
    have r := eq i a
    simp only [proj,Fin.sum_univ_two,smul_eq_mul] at r
    linear_combination r)
  funext i;fin_cases i
  · exact sub_eq_zero.mp (show X 0 0 - Y 0 0 = 0 from congrFun h0 (0,0))
  · exact sub_eq_zero.mp (show X 0 1 - Y 0 1 = 0 from congrFun h0 (0,1))

theorem plane (v : H → ℝ) (hv : AlgebraicIndependent ℚ v)
    (X Y : H → Fin 2 → ℝ)
    (h : ∀ i, ∃ σ : Equiv.Perm H, ∀ a, proj (ray v) (X a) i = proj (ray v) (Y (σ a)) i) :
    ∃ σ : Equiv.Perm H, ∀ a, X a = Y (σ a) := by
  choose f hf using h
  by_contra bad
  obtain ⟨off,_,_,_,m⟩ := necessary (ray v) X Y f le_rfl (by decide) (spark_ray v hv.injective) hf bad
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
  exact off (q 0) (p 0) (M122Plane.clash v hv s l (X ∘ q) (Y ∘ p) (by
    intro i a;simp only [Function.comp_apply,s,p.apply_symm_apply];exact hf i (q a)))
open Polynomial
def vec (p : ℝ[X]) : Fin 2 → ℝ := fun i => p.coeff i.val
theorem lin_form {p : ℝ[X]} (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (vec p 0) + Polynomial.C (vec p 1)*X := by
  simpa [vec,Finset.sum_range_succ] using p.as_sum_range_C_mul_X_pow' (show p.natDegree < 2 by omega)

theorem proj_form {p : ℝ[X]} (hp : p.natDegree ≤ 1) (x : H → ℝ) (i : H) :
    proj (ray x) (vec p) i = p.eval (x i) := by
  conv_rhs => rw [lin_form hp]
  simp only [proj,Fin.sum_univ_two,ray,smul_eq_mul,eval_add,eval_C,eval_mul,eval_X]; norm_num; ring

theorem linear {x : Fin 4 → ℝ} (hx : AlgebraicIndependent ℚ x)
    {p q : Fin 4 → ℝ[X]} (hp : ∀ i,(p i).natDegree ≤ 1) (hq : ∀ i,(q i).natDegree ≤ 1)
    (obs : ∀ i, ∃ g : Equiv.Perm (Fin 4), ∀ j,(p j).eval (x i) = (q (g j)).eval (x i)) :
    ∃ g : Equiv.Perm (Fin 4), ∀ j,p j=q (g j) := by
  have m (i : H) : ∃ g : Equiv.Perm H,∀ j,proj (ray x) ((vec ∘ p) j) i =
      proj (ray x) ((vec ∘ q) (g j)) i := by
    obtain ⟨g,hg⟩ := obs i
    exact ⟨g,fun j => (proj_form (hp j) x i).trans ((hg j).trans (proj_form (hq (g j)) x i).symm)⟩
  obtain ⟨g,hg⟩ := M122Plane.plane x hx _ _ m
  refine ⟨g,fun i => ?_⟩
  have e : vec (p i) = vec (q (g i)) := hg i
  exact (lin_form (hp i)).trans (by rw [e,←lin_form (hq (g i))])
end M122Plane
#print axioms M122Plane.spark_ray
#print axioms M122Plane.plane
#print axioms M122Plane.linear

import Check119.Cyclic122Affine
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre
open scoped Classical
variable {m D : ℕ} {T : Finset Node} {G : Finset ℝ} {A : Family}
def slide (m : ℕ) (z : Node) : ℝ :=
  match z with
  | none => 0
  | some x => (x-m)⁻¹
def atFinite (T : Finset Node) : Finset ℝ := T.filterMap id (by simp;grind)
@[simp] theorem finite_mem {x : ℝ} : x ∈ atFinite T ↔ some x ∈ T := by simp [atFinite]
theorem away (T : Finset Node) : ∃ m : ℕ,some (m:ℝ) ∉ T := by
  have inf : Set.Infinite (Set.range fun m : ℕ => (m:ℝ)) :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨x,⟨m,rfl⟩,k⟩ := inf.exists_notMem_finset (atFinite T)
  exact ⟨m,fun z => k (finite_mem.mpr z)⟩
theorem slide_inj (n : some (m:ℝ) ∉ T) : Set.InjOn (slide m) T := by
  rintro (_|x) hx (_|y) hy e
  · rfl
  · have t : y=m := sub_eq_zero.mp (inv_eq_zero.mp e.symm)
    exact (n (t ▸ hy)).elim
  · have t : x=m := sub_eq_zero.mp (inv_eq_zero.mp e)
    exact (n (t ▸ hx)).elim
  exact congrArg some (sub_left_inj.mp (inv_injective e))

theorem chart_match (n : some (m:ℝ) ∉ T) (bad : ¬Works D T) :
    ¬ Works D (Affine (T.image (slide m))) := by
  intro ok
  apply bad
  intro p q hp hq e
  have bound (r : Pol) (hr : r.natDegree ≤ D) : (turn D (m:ℝ) r).natDegree ≤ D := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [turn,coeff_reflect,←revAtFun_eq,revAtFun,if_neg hi.not_ge]
    exact coeff_eq_zero_of_natDegree_lt ((show (r.comp (X+C (m:ℝ))).natDegree ≤ D by
      simpa only [natDegree_comp,natDegree_X_add_C,mul_one] using hr).trans_lt hi)
  have rows : ∀ x ∈ Affine (T.image (slide m)),same
      (read D x ∘ (turn D (m:ℝ) ∘ p)) (read D x ∘ (turn D (m:ℝ) ∘ q)) := by
    intro x hx
    obtain ⟨_,a,rfl⟩ := mem_image.mp hx
    obtain ⟨y,b,rfl⟩ := mem_image.mp a
    obtain ⟨g,h⟩ := e y b
    refine ⟨g,fun i => ?_⟩
    let r := p i-q (g i)
    have dr : r.natDegree ≤ D := (natDegree_sub_le ..).trans (max_le (hp i) (hq _))
    change eval (slide m y) (turn D (m:ℝ) (p i))=eval (slide m y) (turn D (m:ℝ) (q (g i)))
    rw [←sub_eq_zero,←eval_sub,←turn_sub]
    change eval (slide m y) (turn D (m:ℝ) r)=0
    cases y with
    | some x =>
      exact turn_zero dr (by unfold r;rw [eval_sub,sub_eq_zero];exact h i)
        (sub_ne_zero.mpr (fun t => n (t ▸ b)))
    | none =>
      have z : r.coeff D=0 := by unfold r;rw [coeff_sub,sub_eq_zero];exact h i
      change eval 0 (turn D (m:ℝ) r)=0
      rw [←coeff_zero_eq_eval_zero,turn,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero]
      rcases Nat.eq_or_lt_of_le dr with t|t
      · rw [←t,←show (r.comp (X+C (m:ℝ))).natDegree=r.natDegree by simp only [natDegree_comp,natDegree_X_add_C,mul_one],
          coeff_natDegree,leadingCoeff_comp (by rw [natDegree_X_add_C];decide)]
        rw [←t,coeff_natDegree] at z
        simp [z]
      exact coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_comp,natDegree_X_add_C,mul_one] using t)
  obtain ⟨g,h⟩ := ok _ _ (fun i => bound _ (hp i)) (fun i => bound _ (hq i)) rows
  refine ⟨g,fun i => sub_eq_zero.mp ?_⟩
  have z : turn D (m:ℝ) (p i-q (g i))=0 := by rw [turn_sub,sub_eq_zero];exact h i
  rwa [turn,reflect_eq_zero_iff,comp_X_add_C_eq_zero_iff] at z

def moved (m : ℕ) (G : Finset ℝ) := G.image (fun x : ℝ => (x-m)⁻¹)
theorem moved_card (m : ℕ) (G : Finset ℝ) : (moved m G).card=G.card :=
  by unfold moved;apply card_image_of_injective;intro x y e;exact sub_left_inj.mp (inv_injective e)
theorem slide_free (n : (m:ℝ) ∉ G) (h : Free A G) : Free A (moved m G) := by
  intro f
  obtain ⟨b,t⟩ := h (fun x => -(x-m)^2*f (x-m)⁻¹)
  refine ⟨b,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have z : x-m ≠ 0 := sub_ne_zero.mpr fun e => n (e ▸ hx)
  rw [Derivation.leibniz_inv,map_sub,Derivation.map_natCast,sub_zero,t x hx,smul_eq_mul]
  field_simp
end Cyclic122
#print axioms Cyclic122.chart_match
#print axioms Cyclic122.slide_free

import Check119.P50Core
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
set_option maxHeartbeats 900000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}

abbrev Space (d : ℕ) := Submodule ℝ (Vec d)
abbrev Form (d : ℕ) := Dual ℝ (Vec d)

theorem avoid (U : Space d) (s : Finset (Vec d)) (out : ∀ x ∈ s,x ∉ U) :
    ∃ f : Form d,U ≤ LinearMap.ker f ∧ ∀ x ∈ s,f x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨f,k,n⟩ := ih (fun y h => out y (mem_insert_of_mem h))
    obtain ⟨g,t,u⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (out x (mem_insert_self _ _)) inferInstance
    have l : U ≤ LinearMap.ker g := by
      intro y hy
      have e : g y ∈ U.map g := mem_map_of_mem hy
      rwa [u,mem_bot] at e
    obtain ⟨a,_,h⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset
      ((insert x s).image (fun y => -f y/g y))
    refine ⟨f+a • g,?_,?_⟩
    · intro y hy
      simp only [LinearMap.mem_ker,LinearMap.add_apply,LinearMap.smul_apply,
        LinearMap.mem_ker.mp (k hy),LinearMap.mem_ker.mp (l hy),smul_zero,add_zero]
    intro y hy
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    intro e
    by_cases gy : g y=0
    · rcases mem_insert.mp hy with rfl|m
      · exact t gy
      exact n y m (by simpa [gy] using e)
    exact h (mem_image.mpr ⟨y,hy,(div_eq_iff gy).mpr (by linarith)⟩)

def Balance (a b : Fin q → Vec d) (W : Space d) :=
  ∀ f : Form d,W ≤ LinearMap.ker f →
    ((∃ i,f (a i)=0) ↔ (∃ i,f (b i)=0))

variable {a b : Fin q → Vec d} {W : Space d}
theorem Balance.lift (h : Balance a b W) (U : Space d) (sub : W ≤ U) :
    (∃ i,a i ∈ U) ↔ (∃ i,b i ∈ U) := by
  have go (a b : Fin q → Vec d) (p : Balance a b W) (t : ∃ i,a i ∈ U) : ∃ i,b i ∈ U := by
    by_contra! no
    obtain ⟨f,l,n⟩ := avoid U (univ.image b) (by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact no i)
    obtain ⟨i,hi⟩ := t
    obtain ⟨j,hj⟩ := (p f (sub.trans l)).mp ⟨i,l hi⟩
    exact n (b j) (mem_image_of_mem b (mem_univ _)) hj
  exact ⟨go a b h,go b a (fun f k => (h f k).symm)⟩

theorem Balance.include_right (h : Balance a b W) (none : ¬∃ i,a i ∈ W) (j : Fin q) :
    b j ∈ W ⊔ span ℝ (Set.range a) := by
  obtain ⟨i,hi⟩ := (h.lift (W ⊔ span ℝ {b j}) le_sup_left).mpr
    ⟨j,mem_sup_right (subset_span (Set.mem_singleton _))⟩
  obtain ⟨x,hx,y,hy,e⟩ := mem_sup.mp hi
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
  have nz : t ≠ 0 := by rintro rfl;rw [zero_smul,add_zero] at e;exact none ⟨i,e ▸ hx⟩
  let U := W ⊔ span ℝ (Set.range a)
  have u : a i ∈ U := mem_sup_right (subset_span (Set.mem_range_self _))
  have v : x ∈ U := mem_sup_left hx
  have ty : t • b j ∈ U := by rw [←add_sub_cancel_left x (t • b j),e];exact U.sub_mem u v
  simpa [smul_smul,nz] using U.smul_mem t⁻¹ ty
end Direct52

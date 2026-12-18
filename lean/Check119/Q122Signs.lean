import Mathlib.Tactic.LinearCombination
import Check119.Q122ParamGrass
namespace Q122
open Finset Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V]
abbrev Forms (V : Type) [AddCommGroup V] [Module ℝ V] := Fin 3 → Dual ℝ V
def full (u : Forms V) : Prop := ∀ x : V, (∀ i,u i x = 0) → x = 0

theorem replace (u : Forms V) (h : full u) (i : Fin 3) (g : Dual ℝ V) :
    full (Function.update u i (u i + g)) ∨ full (Function.update u i (u i - g)) := by
  classical
  by_cases a : full (Function.update u i (u i + g))
  · exact Or.inl a
  right
  unfold full at a
  push Not at a
  obtain ⟨x,hx,nx⟩ := a
  intro y hy
  have xx : u i x + g x = 0 := by simpa using hx i
  have yy : u i y - g y = 0 := by simpa using hy i
  have ax (j) (ne : j ≠ i) : u j x = 0 := by simpa [ne] using hx j
  have ay (j) (ne : j ≠ i) : u j y = 0 := by simpa [ne] using hy j
  have n : u i x ≠ 0 := by
    intro z;apply nx;apply h;intro j
    by_cases e : j=i
    · rwa [e]
    exact ax j e
  have rel : u i x • y - u i y • x = 0 := by
    apply h
    intro j;by_cases e : j=i
    · simp [e,mul_comm]
    simp [ax _ e,ay _ e]
  have m := congrArg g rel
  simp only [map_sub,map_smul,smul_eq_mul,map_zero] at m
  have t : u i y = 0 := by
    apply (mul_eq_zero.mp (show u i x * u i y = 0 by
      linear_combination ((u i y)/2)*xx + ((u i x)/2)*yy + m/2)).resolve_left n
  apply h;intro j;by_cases e : j=i
  · rwa [e]
  exact ay j e

theorem orient (f g : Forms V) (h : full f) :
    ∃ u w : Forms V, full u ∧
      ∀ i, (u i=f i+g i ∧ w i=f i-g i) ∨ (u i=f i-g i ∧ w i=f i+g i) := by
  classical
  have choose (s : Finset (Fin 3)) : ∃ u : Forms V, full u ∧
      (∀ i ∈ s,u i=f i+g i ∨ u i=f i-g i) ∧ ∀ i ∉ s,u i=f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f,h,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨u,hu,sel,left⟩ := ih
      rcases replace u hu i (g i) with a|a
      all_goals
        refine ⟨_,a,?_,?_⟩
        · intro j hj
          rcases mem_insert.mp hj with rfl|v
          · simp [left _ hi]
          · have ne : j ≠ i := fun e => hi (e ▸ v)
            simpa [ne] using sel _ v
        · intro j hj
          simp only [mem_insert,not_or] at hj
          simp [hj.1,left j hj.2]
  obtain ⟨u,a,b,_⟩ := choose univ
  refine ⟨u,fun i => if u i=f i+g i then f i-g i else f i+g i,a,fun i => ?_⟩
  dsimp only
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  · exact Or.inr ⟨(b _ (mem_univ i)).resolve_left (by assumption),rfl⟩
end
end Q122
#print axioms Q122.orient

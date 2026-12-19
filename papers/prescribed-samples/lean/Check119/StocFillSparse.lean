import Check119.StocFillRound
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

open Finset
namespace StocFill119
variable {I : Type} [DecidableEq I] [Fintype I]

def proj (t : ℕ) (S : Finset (Finset I)) :
    (Finset I → ℚ) →ₗ[ℚ] ((↥(low I t) ⊕ ↥(Sᶜ)) → ℚ) where
  toFun x := Sum.elim (fun A => moment x A.val) (fun B => x B.val)
  map_add' x y := by
    funext i
    cases i with
    | inl A => exact mom_add x y A.val
    | inr B => rfl
  map_smul' a x := by
    funext i
    cases i with
    | inl A =>
      change moment (fun B => a*x B) A.val = a*moment x A.val
      simp only [moment,← sum_filter,mul_sum]
    | inr B => rfl

theorem direction (t : ℕ) (S : Finset (Finset I)) (lt : (low I t).card < S.card) :
    ∃ g : Finset I → ℚ, (∀ A ∈ low I t,moment g A = 0) ∧
      (∀ B ∉ S,g B = 0) ∧ ∃ B, 0 < g B := by
  have hn : ¬Function.Injective (proj t S) := by
    intro he
    have h := LinearMap.finrank_le_finrank_of_injective he
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,
      card_compl] at h
    have le := card_le_univ S
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,ne⟩ := hn
  have e : ∃ B, x B ≠ y B := by
    by_contra! he
    exact ne (funext he)
  obtain ⟨B,hB⟩ := e
  have step (u v : Finset I → ℚ) (eq : proj t S u = proj t S v) (p : v B < u B) :
      ∃ g : Finset I → ℚ, (∀ A ∈ low I t,moment g A = 0) ∧
      (∀ B ∉ S,g B = 0) ∧ ∃ B, 0 < g B := by
    have z : proj t S (u-v) = 0 := by rw [map_sub,eq,sub_self]
    exact ⟨u-v,fun A h => congrFun z (.inl ⟨A,h⟩),
      fun i h => congrFun z (.inr ⟨i,mem_compl.mpr h⟩),B,sub_pos.mpr p⟩
  rcases hB.lt_or_gt with l|g
  · exact step y x hxy.symm l
  · exact step x y hxy g

def supp (w : Finset I → ℚ) := univ.filter fun B => w B ≠ 0

theorem compress (t : ℕ) (w : Finset I → ℚ) (hw : ∀ B, 0 ≤ w B) :
    ∃ v : Finset I → ℚ, (∀ B, 0 ≤ v B) ∧ (supp v).card ≤ (low I t).card ∧
      ∀ A ∈ low I t, moment v A = moment w A := by
  by_cases le : (supp w).card ≤ (low I t).card
  · exact ⟨w,hw,le,fun _ _ => rfl⟩
  obtain ⟨g,hg,van,i,hi⟩ := direction t (supp w) (lt_of_not_ge le)
  obtain ⟨j,hj,minj⟩ := exists_min_image (univ.filter fun B => 0 < g B)
    (fun B => w B/g B) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have pos := (mem_filter.mp hj).2
  let c := w j/g j
  have hc : 0 ≤ c := div_nonneg (hw _) pos.le
  let y := fun B => w B - c*g B
  have hy (B) : 0 ≤ y B := by
    apply sub_nonneg.mpr
    by_cases h : 0 < g B
    · exact (le_div_iff₀ h).mp (minj B (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt h)).trans (hw B)
  have less : (supp y).card < (supp w).card := by
    apply card_lt_card
    have sub : supp y ⊆ supp w := by
      intro B hb
      by_contra h
      have e : w B = 0 := by simpa [supp] using h
      exact (mem_filter.mp hb).2 (by simp [y,e,van B h])
    refine (ssubset_iff_of_subset sub).mpr ⟨j,by_contradiction (fun h => pos.ne' (van j h)),?_⟩
    simp [supp,y,c,div_mul_cancel₀ _ pos.ne']
  obtain ⟨v,hv,lc,hm⟩ := compress t y hy
  refine ⟨v,hv,lc,fun A h => (hm A h).trans ?_⟩
  have e : moment y A = moment w A - c*moment g A := by
    simp only [moment,y,← sum_filter,sum_sub_distrib,mul_sum]
  rw [e,hg A h,mul_zero,sub_zero]
termination_by (supp w).card

end StocFill119
#print axioms StocFill119.direction
#print axioms StocFill119.compress

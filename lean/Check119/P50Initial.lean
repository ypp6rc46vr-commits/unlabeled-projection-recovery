import Check119.P50PermAxes
namespace P50
open Module Finset P50Perm MeasureTheory
open scoped Classical
variable {d : ℕ} {I : Type} [Fintype I] {X Y : Side 4 d}
    {v : I × Fin d → ℝ} {σ : I → Perm 4}

namespace Case

theorem no_five_axis (c : Case v X Y σ) (r : dim X Y = 5) (g : Perm 4) : rank X Y g ≠ 1 := by
  intro a
  let S := univ.filter fun i => rank X Y (σ i) ≤ 2
  have b : S.card ≤ d-1 := by
    apply axis_cap c g S
    intro i hi
    by_contra no
    have := (mem_filter.mp hi).2
    have := away_five c.cx c.off r.ge a no
    omega
  have lo (i : I) : 3 ≤ rank X Y (σ i)+(if i ∈ S then 2 else 0) := by
    have := c.pos (σ i)
    simp [S];split <;> omega
  have q := sum_le_sum (s:=univ) (fun i _ => lo i)
  rw [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,sum_ite_mem,univ_inter,sum_const,smul_eq_mul] at q
  have u := c.cap g
  rw [r,a] at u
  norm_num [price] at u
  have := c.hd
  omega

theorem remaining (c : Case v X Y σ) :
    (dim X Y = 3 ∧ d ≤ 10 ∧ ∃ i,rank X Y (σ i) = 1) ∨
    (dim X Y = 4 ∧ d ≤ 9 ∧ ((∃ i,rank X Y (σ i) = 1) ∨
      (d ≤ 7 ∧ ∃ i,rank X Y (σ i)=2))) ∨
    (dim X Y = 5 ∧ d ≤ 12 ∧ (∃ i,rank X Y (σ i)=2) ∧ ∀ g,rank X Y g ≠ 1) := by
  let p i := rank X Y (σ i)
  have cap (i) : ∑ j,p j < d * dim X Y + price 4 4 (dim X Y) (p i) := c.cap _
  have hd := c.hd
  have m := c.m
  obtain ⟨lo,hi⟩ := c.middle
  have pos (i) : 1 ≤ p i := c.pos _
  by_cases a : ∃ i,p i=1
  · obtain ⟨i,h⟩ := a
    have u := cap i
    have b := Q122.cost_lb p 1 pos
    by_cases r : dim X Y = 3
    · have t : (univ.filter fun i => p i=1).card ≤ 2*(d-1) := rows_three c
      rw [r,h] at u;norm_num [price] at u
      exact Or.inl ⟨r,by omega,i,h⟩
    have y : dim X Y = 4 := by
      by_contra ne;exact c.no_five_axis (by omega) _ h
    have t : (univ.filter fun i => p i=1).card ≤ d-1 := rows_four c y.ge
    rw [y,h] at u;norm_num [price] at u
    exact Or.inr (Or.inl ⟨y,by omega,Or.inl ⟨i,h⟩⟩)
  push Not at a
  have two (i) : 2 ≤ p i := by have := a i;have := pos i;omega
  have tr : dim X Y = 3 ∨ dim X Y = 4 ∨ dim X Y = 5 := by omega
  by_cases e : ∃ i,p i=2
  · obtain ⟨i,h⟩ := e
    have u := cap i
    have b := Q122.total_lb p 2 two
    rcases tr with r|r|r <;> rw [r,h] at u <;> norm_num [price] at u
    · omega
    · exact Or.inr (Or.inl ⟨r,by omega,Or.inr ⟨by omega,i,h⟩⟩)
    exact Or.inr (Or.inr ⟨r,by omega,⟨i,h⟩,c.no_five_axis r⟩)
  push Not at e
  have three (i) : 3 ≤ p i := by have := e i;have := two i;omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have b := Q122.total_lb p 3 three
  have u := cap i
  have w : p i ≤ 4 := (bounds X Y _ c.cx c.cy).2
  have z : p i=3 ∨ p i=4 := by have := three i;omega
  rcases tr with r|r|r <;> rcases z with h|h <;> rw [r,h] at u <;> norm_num [price] at u <;> omega
end Case

theorem initial (hd : 13 ≤ d) (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    works v := by
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := setup v alg (by omega) bad
  rcases c.remaining with ⟨_,k,_⟩|⟨_,k,_⟩|⟨_,k,_⟩ <;> omega

theorem threshold (hd : 13 ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ, works v} (3*d-2) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, works v} (3*d-2) := by
  have ae : ∀ᵐ v : Fin (3*d-2) × Fin d → ℝ ∂volume,works v :=
    (Q122.ae_independent _).mono (initial hd)
  refine ⟨⟨ae.exists,?_⟩,⟨ae,?_⟩⟩
  · rintro m ⟨v,hv⟩
    exact le_of_not_gt (fun h => lower (by omega) h v hv)
  · intro m hm
    change ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, works v at hm
    obtain ⟨v,hv⟩ := hm.exists
    exact le_of_not_gt (fun h => lower (by omega) h v hv)
end P50

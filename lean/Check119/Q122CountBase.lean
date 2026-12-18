import Check119.TriSpark
namespace Q122Count
open Finset Equiv Tri119
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Fin 4 → Fin d → ℝ} {σ : I → Perm (Fin 4)}

omit [Fintype I] in
theorem separate (sp : Spark v) {x y : Fin d → ℝ}
    (s : Finset I) (big : d ≤ s.card) (agree : ∀ i ∈ s, proj v x i = proj v y i) :
    x = y := by
  have z (i) (hi : i ∈ s) : proj v (x-y) i = 0 := by
    unfold proj
    simp only [Pi.sub_apply,smul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (agree i hi)
  exact sub_eq_zero.mp (funext (sp s big (x-y) z))

theorem capacity (hd : 2 ≤ d) (sp : Spark v) (x y : Fin d → ℝ) (ne : x ≠ y) :
    (univ.filter fun i => proj v x i = proj v y i).card ≤ d - 1 := by
  by_contra! h
  exact ne (separate sp _ (by omega : d ≤ (univ.filter fun i => proj v x i = proj v y i).card)
    (fun _ e => (mem_filter.mp e).2))

omit [Fintype I] in
theorem bins {A : Type} [DecidableEq A] {s : Finset I} {T : Finset A} {g : I → A}
    (maps : ∀ i ∈ s, g i ∈ T) (k : ℕ)
    (bound : ∀ a ∈ T, (s.filter fun i => g i = a).card ≤ k) : s.card ≤ T.card * k := by
  rw [card_eq_sum_card_fiberwise (s:=s) (t:=T) (f:=g) maps]
  simpa using sum_le_sum bound

theorem fixMatches {u z : Fin 4 → ℝ} (τ ρ : Perm (Fin 4)) (S : Finset (Fin 4))
    (agree : ∀ a ∈ S, u a = z (τ a)) (row : ∀ a, u a = z (ρ a)) :
    ∃ t : Perm (Fin 4), (∀ a ∈ S, t a = τ a) ∧ ∀ a, u a = z (t a) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨ρ,by simp,row⟩
  | @insert a S ha ih =>
    obtain ⟨t,h,p⟩ := ih (fun b hb => agree b (mem_insert_of_mem hb))
    have e : z (t a) = z (τ a) := (p a).symm.trans (agree a (mem_insert_self _ _))
    refine ⟨swap (t a) (τ a) * t,fun b hb => ?_,fun b => ?_⟩
    · rw [Perm.mul_apply]
      rcases mem_insert.mp hb with rfl|hs
      · simp
      have ba : b ≠ a := by rintro rfl;contradiction
      rw [swap_apply_of_ne_of_ne (t.injective.ne ba) (by rw [h b hs];exact τ.injective.ne ba),h b hs]
    rw [p b,Perm.mul_apply]
    by_cases l : t b = t a
    · simp [l,e]
    by_cases r : t b = τ a
    · simp [r,e]
    rw [swap_apply_of_ne_of_ne l r]
end Q122Count
#print axioms Q122Count.separate
#print axioms Q122Count.capacity
#print axioms Q122Count.bins
#print axioms Q122Count.fixMatches

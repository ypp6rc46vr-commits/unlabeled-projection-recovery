import Check119.Lower53Match
set_option maxHeartbeats 1400000
namespace Rainbow53
open P50 Finset
variable {d D : ℕ}

open Module Submodule
def Scaled (a b : C → Vec d) :=
  (∀ i,a i≠0) ∧ 2 ≤ finrank ℝ (span ℝ (Set.range a)) ∧
    ∀ i,∃ t : ℝ,t≠0 ∧ t≠1 ∧ b i=t • a i

theorem build [NeZero D] (A : Table D) (p : Spark A) :
    ∃ a b : C → Vec (D+1),Scaled a b ∧ ∀ i,Same (A i ∘ cloud a b) (A i ∘ cloud b a) := by
  obtain ⟨u,h,inj,n,v,w,zero⟩ := choose_three p
  let a := fun i => h (i+1) • u i
  let b := fun i => h (i+2) • u i
  have va (i) : A none (a i)=h (i+1) := by simp [a,v]
  have vb (i) : A none (b i)=h (i+2) := by simp [b,v]
  have wa (i) : A (some none) (a i)=h (i+1)*h i := by simp [a,w]
  have wb (i) : A (some none) (b i)=h (i+2)*h i := by simp [b,w]
  have nz (i) : a i≠0 := by
    intro z;have l := va i
    rw [z,map_zero] at l;exact n _ l.symm
  refine ⟨a,b,⟨nz,?_,?_⟩,?_⟩
  · have st : span ℝ {a 0} < span ℝ (Set.range a) := by
      refine lt_iff_le_not_ge.mpr ⟨span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _)),?_⟩
      intro le
      obtain ⟨t,ht⟩ := mem_span_singleton.mp (le (subset_span (Set.mem_range_self 1)))
      have x := congrArg (A none) ht
      have y := congrArg (A (some none)) ht
      rw [map_smul,va,va,smul_eq_mul] at x
      rw [map_smul,wa,wa,smul_eq_mul,←mul_assoc,x] at y
      exact (by decide : (0:C)≠1) (inj (mul_left_cancel₀ (n _) y))
    have m := finrank_lt_finrank_of_lt st
    rw [finrank_span_singleton (nz _)] at m
    exact m
  · intro i
    refine ⟨h (i+2)/h (i+1),div_ne_zero (n _) (n _),?_,?_⟩
    · intro e
      exact (by decide : (2:C)≠1) (add_left_cancel (inj ((div_eq_one_iff_eq (n _)).mp e)))
    unfold a b
    rw [smul_smul,div_mul_cancel₀ _ (n _)]
  rintro (_|(_|j))
  · obtain ⟨s,t⟩ := at_cycle (A none) b a (by intro i;rw [vb,va];fin_cases i <;> rfl)
    exact ⟨s.symm,fun i => by simpa using (t (s.symm i)).symm⟩
  · apply at_cycle
    intro i
    rw [wa,wb,mul_comm]
    fin_cases i <;> rfl
  obtain ⟨i,e⟩ := zero j
  exact at_star _ _ _ i (by simp [a,e,row] at *) (by simp [b,e,row] at *)
end Rainbow53

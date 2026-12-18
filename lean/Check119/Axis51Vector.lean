import Check119.P50PermDim
import Check119.F51Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
set_option maxHeartbeats 750000
namespace Axis51
noncomputable section
open P50 Finset Module
abbrev Pt := Fin 5
abbrev Block := Finset Pt
variable {A B C : Block} {I : Type} [Fintype I]

def flag (A : Block) (p : Pt) : ℝ := if p ∈ A then 1 else 0

theorem mass (h : A.card=2) : ∑ p, flag A p = 2 := by
  simp [flag,h]

theorem outside (h : A.card=2) (k : B.card=2) : ∃ p : Pt, p ∉ A ∧ p ∉ B := by
  have n : (A ∪ B).card < (univ : Block).card := by
    rw [card_univ,Fintype.card_fin]
    linarith [card_union_le A B]
  obtain ⟨x,_,z⟩ := exists_mem_notMem_of_card_lt_card n
  exact ⟨x,by simpa using z⟩

theorem differs (h : A.card=2) (k : B.card=2) (ab : A ≠ B) : ∃ p, p ∈ A ∧ p ∉ B := by
  by_contra! t
  exact ab (eq_of_subset_of_card_le (fun _ z => t _ z) (by omega))

theorem independent (a : A.card=2) (b : B.card=2) (c : C.card=2)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (t x y z : ℝ) (e : ∀ p, t + x*flag A p + y*flag B p + z*flag C p = 0) :
    t=0 ∧ x=0 ∧ y=0 ∧ z=0 := by
  have m := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  simp only [sum_add_distrib,← mul_sum,mass a,mass b,mass c,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_zero] at m
  have ht : t = 0 := by
    by_contra n
    obtain ⟨i,ib,ic⟩ := outside b c
    obtain ⟨j,ja,jc⟩ := outside a c
    obtain ⟨k,ka,kb⟩ := outside a b
    have ex : t+x=0 := by
      by_cases h : i ∈ A
      · simpa [flag,h,ib,ic] using e i
      exact (n (by simpa [flag,h,ib,ic] using e i)).elim
    have ey : t+y=0 := by
      by_cases h : j ∈ B
      · simpa [flag,h,ja,jc] using e j
      exact (n (by simpa [flag,h,ja,jc] using e j)).elim
    have ez : t+z=0 := by
      by_cases h : k ∈ C
      · simpa [flag,h,ka,kb] using e k
      exact (n (by simpa [flag,h,ka,kb] using e k)).elim
    apply n;linarith
  subst t
  obtain ⟨i,ia,ib⟩ := differs a b ab
  obtain ⟨j,ja,jc⟩ := differs a c ac
  obtain ⟨k,kb,kc⟩ := differs b c bc
  have q : x=0 ∨ x+z=0 := by
    by_cases h : i ∈ C
    · exact Or.inr (by simpa [flag,h,ia,ib] using e i)
    exact Or.inl (by simpa [flag,h,ia,ib] using e i)
  have r : x=0 ∨ x+y=0 := by
    by_cases h : j ∈ B
    · exact Or.inr (by simpa [flag,h,ja,jc] using e j)
    exact Or.inl (by simpa [flag,h,ja,jc] using e j)
  have s : y=0 ∨ x+y=0 := by
    by_cases h : k ∈ A
    · exact Or.inr (by simpa [flag,h,kb,kc] using e k)
    exact Or.inl (by simpa [flag,h,kb,kc] using e k)
  refine ⟨rfl,?_⟩
  rcases q with q|q <;> rcases r with r|r <;> rcases s with s|s <;> exact ⟨by linarith,by linarith,by linarith⟩

end
end Axis51
#print axioms Axis51.mass
#print axioms Axis51.outside
#print axioms Axis51.differs
#print axioms Axis51.independent

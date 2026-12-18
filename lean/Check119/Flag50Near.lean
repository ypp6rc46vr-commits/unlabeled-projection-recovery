import Check119.Flag50
namespace Flag50
open Module Submodule Set
noncomputable section
variable {V I : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype I] (c : Data V) (U : I → S V) (b : ℝ)
omit [FiniteDimensional ℝ V] in
theorem cap_cut (r : ℝ) (cap : ∀ W,c.f W ≤ r * dim W) (D : ℝ)
    (bound : ∀ A,c.good A → dim A ≤ D) (pr : 0 ≤ r) : c.f ⊤ ≤ r * D := by
  obtain ⟨A,_,good,e,_⟩ := c.cut ⊤
  rw [← e]
  exact (cap A).trans (mul_le_mul_of_nonneg_left (bound A good) pr)

theorem near (ok : Budget c U b) (D ε : ℝ) (ep : 0 < ε)
    (bound : ∀ A,c.good A → dim A ≤ D) (en : ε * D * D < c.f ⊤) :
    ∃ (H : S V) (t : I → ℝ), 0 < c.f H ∧ (∑ i,t i) ≤ b*c.f ⊤ ∧
      ∀ i,c.f (U i) ≤ t i ∧ (t i < 1 + ε → 1 ≤ c.f (U i) →
        (H ≤ U i ∨ H ⊓ U i = ⊥) ∧ c.f (H ⊔ U i) - c.f H < 1 + ε * D) := by
  have z : dim (⊥ : S V) = 0 := by simp [dim]
  have dp := bound _ c.bot
  rw [z] at dp
  obtain ⟨A,r,t,pos,good,pr,cap,fee,sum,maj⟩ :=
    flag c U b ok (lt_of_le_of_lt (by positivity) en)
  have rbig : ε * D < r := by
    by_contra! le
    have top := cap_cut c r cap D bound pr.le
    linarith [mul_le_mul_of_nonneg_right le dp]
  obtain ⟨H,h,mx⟩ := max_pair c (⊥ < ·) ⟨_,pos⟩ (fun x y => x - r*y - ε*y)
  have ht := mx A pos
  have hd : 1 ≤ dim H := by linarith [step h]
  have cost : r * dim H - c.f H ≤ ε * (D - dim H) := by
    linarith [mul_le_mul_of_nonneg_left (bound _ good) ep.le]
  refine ⟨H,t,?_,sum,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hd pr.le,mul_pos ep (by linarith : 0 < dim H)]
  intro i
  refine ⟨by simpa using maj i _ le_rfl,?_⟩
  intro low one
  have j := maj i (H ⊔ U i) le_sup_right
  have q := c.sup H (U i)
  have e := congrArg (r * ·) (moddim H (U i))
  have m : 0 ≤ r * dim (H ⊓ U i) :=
    mul_nonneg pr.le (by linarith [mono (show ⊥ ≤ H ⊓ U i from bot_le)])
  constructor
  · by_cases bot : H ⊓ U i = ⊥
    · exact Or.inr bot
    left
    by_contra fail
    have lt : H ⊓ U i < H := lt_of_le_not_ge inf_le_left (fun a => fail (a.trans inf_le_right))
    have p := mx (H ⊓ U i) (lt_of_le_of_ne bot_le (Ne.symm bot))
    linarith only [one,q,j,e,low,p,mul_le_mul_of_nonneg_left (step lt) ep.le]
  linarith [mul_le_mul_of_nonneg_left hd ep.le]
end
end Flag50

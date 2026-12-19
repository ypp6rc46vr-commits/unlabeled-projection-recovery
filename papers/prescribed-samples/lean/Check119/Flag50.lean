import Check119.Flag50Base
namespace Flag50
open Module Submodule Set Finset
noncomputable section
variable {V I : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype I] (c : Data V) (U : I → S V) (b : ℝ)
def slack (A : S V) := b * dim A - ∑ i, dim (U i ⊓ A)
def Budget := ∀ A,c.good A → 0 ≤ slack U b A

theorem transition {A H : S V} {r : ℝ} (ah : A ≤ H) (cap : Cap c A r)
    (W : S V) : c.f (W ⊔ A) - c.f A ≤ c.f (W ⊔ H) - c.f H +
      r * (dim (W ⊓ H) - dim (W ⊓ A)) := by
  have z : W ⊔ A ⊔ H = W ⊔ H := by rw [sup_assoc,sup_eq_right.mpr ah]
  have s := c.sup (W ⊔ A) H
  have e := moddim (W ⊔ A) H
  rw [z] at s e
  have h := cap ((W ⊔ A) ⊓ H) (le_inf le_sup_right ah)
  rw [show dim ((W ⊔ A) ⊓ H) - dim A = dim (W ⊓ H) - dim (W ⊓ A) by
    linarith [moddim W A, moddim W H]] at h
  linarith

theorem major (ok : Budget c U b) (A : S V) (a : c.good A) (R : ℝ) (p : 0 ≤ R)
    (bound : Cap c A R) :
    ∃ t : I → ℝ, (∑ i,t i) ≤ b*(c.f ⊤ - c.f A) + R * slack U b A ∧
      ∀ i W,U i ≤ W → c.f (W ⊔ A) - c.f A ≤ t i + R*(dim (W ⊔ A) - dim (U i ⊔ A)) := by
  by_cases eq : c.f A = c.f ⊤
  · refine ⟨fun _ => 0,?_,?_⟩
    · simpa [eq] using mul_nonneg p (ok A a)
    intro i W uw
    have x := c.inc (show W ⊔ A ≤ ⊤ from le_top)
    have y := mul_nonneg p (sub_nonneg.mpr (mono (sup_le_sup uw (le_refl A))))
    linarith
  obtain ⟨H,r,lt,h,pos,cap,fee,nxt⟩ := slope c a (lt_of_le_of_ne (c.inc le_top) eq)
  have rr : r ≤ R := le_of_mul_le_mul_right (fee.ge.trans (bound _ lt.le)) (by linarith [step lt])
  obtain ⟨t,amt,dom⟩ := major ok H h r pos.le nxt
  refine ⟨fun i => t i + r*(dim (U i ⊓ H) - dim (U i ⊓ A)),?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
    have s := mul_le_mul_of_nonneg_right rr (ok A a)
    unfold slack at *
    linarith [congrArg (b * ·) fee]
  intro i W uw
  have m := mul_le_mul_of_nonneg_right rr (sub_nonneg.mpr (mono (sup_le_sup uw (le_refl A))))
  have d := dom i W uw
  have z := transition c lt.le cap W
  have l : dim (W ⊔ H) - dim (U i ⊔ H) + (dim (W ⊓ H) - dim (W ⊓ A)) =
      dim (U i ⊓ H) - dim (U i ⊓ A) + (dim (W ⊔ A) - dim (U i ⊔ A)) := by
    linarith [moddim W A,moddim W H,moddim (U i) H,moddim (U i) A]
  linarith [congrArg (r * ·) l]
termination_by finrank ℝ V - finrank ℝ A
decreasing_by
  have := finrank_lt_finrank_of_lt lt
  have := finrank_le H
  omega

theorem flag (ok : Budget c U b) (lo : 0 < c.f ⊤) :
    ∃ (H : S V) (r : ℝ) (t : I → ℝ), ⊥ < H ∧ c.good H ∧ 0 < r ∧
      (∀ W,c.f W ≤ r * dim W) ∧ c.f H = r * dim H ∧ (∑ i,t i) ≤ b*c.f ⊤ ∧
        ∀ i W,U i ≤ W → c.f W ≤ t i + r*(dim W - dim (U i)) := by
  obtain ⟨H,r,h,g,pos,cap,fee,_⟩ := slope c c.bot (by rw [c.zero];exact lo)
  obtain ⟨t,s,q⟩ := major c U b ok ⊥ c.bot r pos.le cap
  have z : dim (⊥ : S V) = 0 := by simp [dim]
  refine ⟨H,r,t,h,g,pos,fun W => ?_,?_,?_,?_⟩
  · simpa [c.zero,z] using cap W bot_le
  · simpa [c.zero,z] using fee
  · simpa [c.zero,slack,z] using s
  simpa [c.zero] using q
end
end Flag50

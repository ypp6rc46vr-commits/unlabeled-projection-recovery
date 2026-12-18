import Check119.Double122Cost
namespace Double122
noncomputable section
open Finset Equiv
variable {K T E : Type} [Fintype K] [Fintype T] [NormedAddCommGroup E]

theorem far_exact (X Y : K → E) (U V : T → E) (z : E)
    (far : ∀ a b, D X Y + D U V < ‖X a - (V b + z)‖^2 ∧
      D X Y + D U V < ‖Y a - (U b + z)‖^2) :
    D (join X U z) (join Y V z) = D X Y + D U V := by
  obtain ⟨g,hg⟩ := opt (join X U z) (join Y V z)
  have h (i : K ⊕ T) : ‖join X U z i - join Y V z (g i)‖^2 ≤ D X Y + D U V :=
    (single_le_sum (f := fun j => ‖join X U z j - join Y V z (g j)‖^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans (hg.ge.trans (D_join ..))
  have ht (a : K) (b : T) : g (.inl a) ≠ .inr b ∧ g (.inr b) ≠ .inl a := by
    constructor
    · intro e
      have ha := h (.inl a)
      rw [e] at ha
      exact (far a b).1.not_ge ha
    · intro e
      have hb := h (.inr b)
      rw [e,norm_sub_rev] at hb
      exact (far a b).2.not_ge hb
  obtain ⟨p,q,eq⟩ := blocks g ht
  apply le_antisymm (D_join ..)
  rw [hg,eq,joined]
  exact add_le_add (D_le ..) (D_le ..)

variable [NormedSpace ℝ E]
theorem translate (X Y : K → E) (U V : T → E) (v : E) (hv : v ≠ 0) :
    ∃ t : ℝ, D (join X U (t • v)) (join Y V (t • v)) = D X Y + D U V := by
  let b := D X Y + D U V
  let f := fun i : K × T => ‖X i.1 - V i.2‖ + ‖Y i.1 - U i.2‖
  let a := b + 1 + ∑ i, f i
  have h0 : 0 ≤ b := add_nonneg (D_nonneg ..) (D_nonneg ..)
  have hf (i) : 0 ≤ f i := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha : 0 ≤ a := add_nonneg (by linarith) (sum_nonneg fun i _ => hf i)
  let t := a / ‖v‖
  have nv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have nt : ‖t • v‖ = a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha nv.le), div_mul_cancel₀ _ nv.ne']
  refine ⟨t,far_exact _ _ _ _ _ ?_⟩
  intro i j
  have h (x y : E) (hh : ‖x-y‖ ≤ f (i,j)) : b < ‖x - (y + t • v)‖^2 := by
    have hb : b + 1 + ‖x-y‖ ≤ a :=
      add_le_add_left (hh.trans (single_le_sum (fun i _ => hf i) (mem_univ (i,j)))) _
    have hc := norm_sub_norm_le (t • v) (x-y)
    rw [nt, norm_sub_rev (t • v),sub_sub] at hc
    nlinarith [sq_nonneg (‖x - (y + t • v)‖ - 1)]
  exact ⟨h _ _ (le_add_of_nonneg_right (norm_nonneg _)),
    h _ _ (le_add_of_nonneg_left (norm_nonneg _))⟩
end
end Double122
#print axioms Double122.far_exact
#print axioms Double122.translate

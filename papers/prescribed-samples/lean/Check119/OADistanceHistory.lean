import Check119.OADistanceCoeff
import Check119.OASlotsConditional
open Finset OASlots119
namespace OADistance119
variable {I U Z Q D : Type} [Fintype I] [DecidableEq I]
  [DecidableEq Q] [DecidableEq D] [AddCommGroup D]
  (code : U → I → Q) (b : I → Q) (mask : Z → I → D)
  {M : I → Type} (label : ∀ i,M i → Q → D)
  (S : ∀ i, Finset (M i))

def exposeAt (e : ImageIndex b) (d : D) (i : I) : Finset (M i) :=
  if i = e.val.1 then (S i).filter (fun x => label i x e.val.2 = d) else S i

omit [DecidableEq Q] [AddCommGroup D] in
theorem exposed (e : ImageIndex b) (d : D) :
    part (observe b label) e (Fintype.piFinset S) d =
      Fintype.piFinset (exposeAt b label S e d) := by
  ext φ
  rw [part,mem_filter,Fintype.mem_piFinset,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,a⟩ i
    by_cases hi : i = e.val.1
    · subst i
      rw [exposeAt,if_pos rfl]
      exact mem_filter.mpr ⟨h _,a⟩
    rw [exposeAt,if_neg hi]; exact h _
  intro h
  have a := h e.val.1
  rw [exposeAt,if_pos rfl,mem_filter] at a
  refine ⟨fun i => ?_,a.2⟩
  by_cases hi : i = e.val.1
  · subst i; exact a.1
  simpa [exposeAt,hi] using h i

variable [Fintype U] [Fintype Z] [DecidableEq U]

noncomputable def conditionalValue : ℚ :=
  ∑ p ∈ pairs U Z, (calcCoeffs (Fintype.card I/32) (chance S (eqAt code mask label p))
    (eligible code b p.1.1 p.2.1).toList)[Fintype.card I/32]

theorem computed_cost (h : ∀ i, (S i).Nonempty) :
    ((∑ φ ∈ Fintype.piFinset S, cost code b mask label φ : ℕ) : ℚ) /
      (Fintype.piFinset S).card = conditionalValue code b mask label S := by
  unfold cost
  rw [sum_comm,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [← div_eq_mul_inv]
  exact computed_conditional S _ h _

theorem computed_exposed (e : ImageIndex b) (d : D)
    (h : (part (observe b label) e (Fintype.piFinset S) d).Nonempty) :
    ((∑ φ ∈ part (observe b label) e (Fintype.piFinset S) d, cost code b mask label φ : ℕ) : ℚ) /
      (part (observe b label) e (Fintype.piFinset S) d).card =
      conditionalValue code b mask label (exposeAt b label S e d) := by
  rw [exposed] at h ⊢
  obtain ⟨φ,hφ⟩ := h
  exact computed_cost _ _ _ _ _ (fun i => ⟨φ i,Fintype.mem_piFinset.mp hφ i⟩)

omit [Fintype U] [Fintype Z] [DecidableEq U] [Fintype I] [DecidableEq I] in
theorem chance_slots (L : ∀ i, {q // q ≠ b i} → D)
    (C : ∀ i, Finset (Slot (b i))) (p : Pair U Z) (i : I)
    (ha : code p.1.1 i ≠ b i) (hc : code p.2.1 i ≠ b i) :
    chance C (eqAt code mask (fun i => extendLabel (b i) (L i)) p) i =
      probability (C i) (L i) ⟨_,ha⟩ ⟨_,hc⟩ (mask p.2.2 i - mask p.1.2 i) := by
  have he (u : Slot (b i)) :
      eqAt code mask (fun j => extendLabel (b j) (L j)) p i u ↔
      L i (u ⟨_,ha⟩) - L i (u ⟨_,hc⟩) = mask p.2.2 i - mask p.1.2 i := by
    simp only [eqAt,extendLabel,dif_pos ha,dif_pos hc,sub_eq_sub_iff_add_eq_add]
    rw [add_comm (mask p.1.2 i)]
  have ef : (C i).filter (eqAt code mask (fun j => extendLabel (b j) (L j)) p i) =
      (C i).filter (fun u => L i (u ⟨_,ha⟩) - L i (u ⟨_,hc⟩) = mask p.2.2 i - mask p.1.2 i) :=
    filter_congr (fun u _ => he u)
  rw [chance,probability,ef]

end OADistance119
#print axioms OADistance119.computed_cost
#print axioms OADistance119.computed_exposed
#print axioms OADistance119.chance_slots

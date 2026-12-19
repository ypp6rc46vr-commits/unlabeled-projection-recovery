import Check119.OARandom
import Mathlib.FieldTheory.Finiteness

open Matrix Module Finset Function
namespace OARankStep119
noncomputable section
open scoped Classical

variable {H E J Q : Type} [Field Q] [Fintype E]
abbrev Space (E Q : Type) [Field Q] := Submodule Q (E → Q)

def step (S : Space E Q) (v : E → Q) : Space E Q := S ⊔ Submodule.span Q {v}

theorem step_rank (S : Space E Q) (v : E → Q) :
    finrank Q (step S v) =
    if v ∈ S then finrank Q S else finrank Q S + 1 := by
  by_cases hv : v ∈ S
  · rw [if_pos hv,step,sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v S).mpr hv)]
  · have e := S.finrank_sup_add_finrank_inf_eq (Submodule.span Q {v})
    rw [(Submodule.disjoint_span_singleton_of_notMem hv).eq_bot,finrank_bot,add_zero,
      finrank_span_singleton (K := Q) (v := v) (fun h => hv (h.symm ▸ S.zero_mem))] at e
    rw [if_neg hv]
    exact e

omit [Fintype E] in
theorem matrix_step [Fintype J] (A : Matrix E J Q) (v : E → Q) :
    let B : Matrix E (Option J) Q := Matrix.of fun i j => j.elim (v i) (A i)
    B.rank = finrank Q (step (Submodule.span Q (Set.range A.col)) v) := by
  intro B
  have e : Set.range B.col = insert v (Set.range A.col) := by
    ext y
    constructor
    · rintro ⟨_|j,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j,rfl⟩
    · rintro (rfl|⟨j,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some j,rfl⟩
  rw [rank_eq_finrank_span_cols,e,Submodule.span_insert,sup_comm]
  rfl

variable [Fintype Q] [DecidableEq E]

theorem step_sum (S : Space E Q) (f : ℕ → ℕ) :
    let q := Fintype.card Q
    let b := Fintype.card E
    let a := finrank Q S
    (∑ v : E → Q, f (finrank Q (step S v))) =
      q^a * f a + (q^b-q^a) * f (a+1) := by
  intro q b a
  have stay : (univ.filter (fun v => v ∈ S)).card = q^a := by
    rw [← Fintype.card_subtype]
    exact Module.card_eq_pow_finrank (K := Q) (V := S)
  have total := filter_card_add_filter_neg_card_eq_card (s := univ) (fun v => v ∈ S)
  rw [stay,card_univ,Fintype.card_fun] at total
  have rise : (univ.filter (fun v => v ∉ S)).card = q^b-q^a := Nat.eq_sub_of_add_eq'
    total
  simp_rw [step_rank,apply_ite f]
  rw [sum_ite,sum_const,sum_const,stay,rise]
  rfl

variable [Fintype H] [DecidableEq H]

/-- Every projected column has the same number of full-column extensions. -/
theorem restrict_sum (α : E ↪ H) (f : (E → Q) → ℕ) :
    (∑ x : H → Q, f (x ∘ α)) =
    Fintype.card Q ^ (Fintype.card H - Fintype.card E) * ∑ y, f y := by
  let L (x : H → Q) := x ∘ α
  have hs : Surjective L := fun y => ⟨extend α y 0, funext (α.injective.extend_apply _ _)⟩
  have size := OARandom119.fiber_card L hs (fun _ _ => rfl)
  rw [Fintype.card_fun,Fintype.card_fun] at size
  have eq : OARandom119.bad (fun x => L x = 0) =
      Fintype.card Q ^ (Fintype.card H - Fintype.card E) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Fintype.card_pos (α := Q)) (n := Fintype.card E))
    rw [size,← pow_add,Nat.add_sub_of_le (Fintype.card_le_of_injective _ α.injective)]
  rw [← sum_fiberwise univ L, mul_sum,← eq]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨d,hd⟩ := hs y
  have ce : (univ.filter (fun x => L x = y)).card =
      OARandom119.bad (fun x => L x = 0) := by
    symm
    apply card_equiv (Equiv.addRight d)
    intro x
    simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,
      show L (x+d) = L x + L d from rfl,hd,add_eq_right]
  rw [sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2),sum_const,ce]
  rfl

end
end OARankStep119
#print axioms OARankStep119.step_rank
#print axioms OARankStep119.matrix_step
#print axioms OARankStep119.step_sum
#print axioms OARankStep119.restrict_sum

namespace OARankStep119
open scoped Classical
variable {H E Q : Type} [Field Q] [Fintype E] [DecidableEq E] [Fintype Q]
  [Fintype H] [DecidableEq H]

theorem transition (α : E ↪ H) (S : Space E Q) (f : ℕ → ℕ) :
    let q := Fintype.card Q
    let h := Fintype.card H
    let b := Fintype.card E
    let a := finrank Q S
    (∑ x : H → Q, f (finrank Q (step S (x ∘ α)))) =
    q^(h-b) * (q^a * f a + (q^b - q^a) * f (a+1)) := by
  intro q h b a
  rw [restrict_sum α (fun v => f (finrank Q (step S v))),step_sum S f]

theorem transition_count (α : E ↪ H) (S : Space E Q) :
    let q := Fintype.card Q
    let h := Fintype.card H
    let b := Fintype.card E
    let a := finrank Q S
    let r (x : H → Q) := finrank Q (step S (x ∘ α))
    (univ.filter (fun x => r x = a)).card = q^(h-b) * q^a ∧
      (univ.filter (fun x => r x = a+1)).card = q^(h-b) * (q^b-q^a) := by
  intro q h b a r
  constructor
  · simpa [sum_boole,a] using transition α S (fun k => if k = a then 1 else 0)
  · simpa [sum_boole,a] using transition α S (fun k => if k = a+1 then 1 else 0)

/-- Count over all remaining full columns. test j indicates whether this
rank condition actually selects column j. f is a terminal score on ranks. -/
def future (q h b : ℕ) (f : ℕ → ℕ) : (n : ℕ) → (Fin n → Bool) → ℕ → ℕ
  | 0, _, a => f a
  | n+1, test, a =>
    let g := future q h b f n (fun i => test i.succ)
    if test 0 then q^(h-b) * (q^a * g a + (q^b-q^a) * g (a+1)) else q^h * g a

noncomputable def finish (α : E ↪ H) : (n : ℕ) → (Fin n → Bool) → Space E Q →
    (Fin n → H → Q) → Space E Q
  | 0, _, S, _ => S
  | n+1, test, S, x =>
    finish α n (fun i => test i.succ) (if test 0 then step S (x 0 ∘ α) else S)
      (fun i => x i.succ)

theorem exact_recurrence (α : E ↪ H) (f : ℕ → ℕ) (n : ℕ) (test : Fin n → Bool)
    (S : Space E Q) :
    (∑ x : Fin n → H → Q, f (finrank Q (finish α n test S x))) =
      future (Fintype.card Q) (Fintype.card H) (Fintype.card E) f n test (finrank Q S) := by
  induction n generalizing S with
  | zero => simp [finish,future]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => H → Q)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have head (x xs) : e (x,xs) 0 = x := @Fin.cons_zero n (fun _ => H → Q) x xs
    have tail (x xs) (i : Fin n) : e (x,xs) i.succ = xs i := @Fin.cons_succ n (fun _ => H → Q) x xs i
    let g := future (Fintype.card Q) (Fintype.card H) (Fintype.card E) f n (fun i => test i.succ)
    have inner (x : H → Q) :
        (∑ xs, f (finrank Q (finish α (n+1) test S (e (x,xs))))) =
        g (finrank Q (if test 0 then step S (x ∘ α) else S : Space E Q)) := by
      unfold g
      rw [← ih]
      refine sum_congr rfl fun xs _ => ?_
      have eq : (fun i => e (x,xs) i.succ) = xs := funext (tail x xs)
      rw [finish,head,eq]
    rw [sum_congr rfl (fun x _ => inner x)]
    cases ht : test 0 with
    | false =>
      change (∑ _x : H → Q, g (finrank Q S)) = _
      simp only [future,ht,Bool.false_eq_true,if_false,sum_const,card_univ,Fintype.card_fun]
      rfl
    | true =>
      simp only [future,ht,if_true]
      exact transition α S g

end OARankStep119
#print axioms OARankStep119.transition
#print axioms OARankStep119.transition_count
#print axioms OARankStep119.exact_recurrence

namespace OARankStep119
variable {H E Q : Type} [Field Q]

theorem finish_le (α : E ↪ H) (n : ℕ) (test : Fin n → Bool)
    (S : Space E Q) (x : Fin n → H → Q) (W : Space E Q) :
    finish α n test S x ≤ W ↔ S ≤ W ∧ ∀ i, test i → x i ∘ α ∈ W := by
  induction n generalizing S with
  | zero => simp [finish]
  | succ n ih =>
    rw [finish,ih,Fin.forall_fin_succ]
    cases h : test 0 <;> simp [step,sup_le_iff,Submodule.span_singleton_le_iff_mem,and_assoc]

theorem finish_matrix (α : E ↪ H) (n : ℕ) (test : Fin n → Bool) (x : Fin n → H → Q) :
    let M : Matrix E {i // test i = true} Q := Matrix.of fun j i => x i.val (α j)
    M.rank = finrank Q (finish α n test ⊥ x) := by
  intro M
  have e : Submodule.span Q (Set.range M.col) = finish α n test ⊥ x := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ((finish_le α n test ⊥ x _).mp le_rfl).2 i.val i.property
    · apply (finish_le _ _ _ _ _ _).mpr
      exact ⟨bot_le,fun i hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩⟩
  rw [rank_eq_finrank_span_cols,e]

end OARankStep119
#print axioms OARankStep119.finish_le
#print axioms OARankStep119.finish_matrix

namespace OARankStep119
variable {X : Type} [Fintype X]

def prepend {n : ℕ} (c : X) (w : Fin n → X) := (Fin.consEquiv (n := n) (fun _ => X)) (c,w)

omit [Fintype X] in
theorem head_prepend {n : ℕ} (c : X) (w : Fin n → X) : prepend c w 0 = c :=
  @Fin.cons_zero n (fun _ => X) c w

omit [Fintype X] in
theorem tail_prepend {n : ℕ} (c : X) (w : Fin n → X) (i : Fin n) :
    prepend c w i.succ = w i := @Fin.cons_succ n (fun _ => X) c w i

def residual {n : ℕ} (F : (Fin (n+1) → X) → ℕ) (c : X) (w : Fin n → X) :=
  F (prepend c w)

/-- Every next column minimizes the sum over all completions. The denominator
does not depend on this choice. Arbitrary ties are allowed. -/
def Greedy : (n : ℕ) → ((Fin n → X) → ℕ) → (Fin n → X) → Prop
  | 0, _, _ => True
  | n+1, F, w =>
    (∀ c, (∑ u, residual F (w 0) u) ≤ ∑ u, residual F c u) ∧
      Greedy n (residual F (w 0)) (fun i => w i.succ)

theorem greedy_exists [Nonempty X] (n : ℕ) (F : (Fin n → X) → ℕ) :
    ∃ w, Greedy n F w := by
  induction n with
  | zero => exact ⟨Fin.elim0,by rw [Greedy]; trivial⟩
  | succ n ih =>
    obtain ⟨c,_,hc⟩ := exists_min_image univ (fun c => ∑ u, residual F c u) univ_nonempty
    obtain ⟨w,hw⟩ := ih (residual F c)
    refine ⟨prepend c w,?_⟩
    rw [Greedy,head_prepend,show (fun i => prepend c w i.succ) = w from funext (tail_prepend c w)]
    exact ⟨fun x => hc x (mem_univ x),hw⟩

theorem greedy_zero (n : ℕ) (F : (Fin n → X) → ℕ) (w : Fin n → X)
    (hw : Greedy n F w) (h : (∑ x, F x) < Fintype.card X ^ n) : F w = 0 := by
  induction n with
  | zero =>
    have e : (∑ x, F x) = F w := by simp [Subsingleton.elim w default]
    rw [e,pow_zero] at h
    omega
  | succ n ih =>
    rw [Greedy] at hw
    let e := Fin.consEquiv (n := n) (fun _ => X)
    have split : w = prepend (w 0) (fun i => w i.succ) := (e.apply_symm_apply w).symm
    rw [← e.sum_comp, Fintype.sum_prod_type,pow_succ'] at h
    have small : (∑ u, residual F (w 0) u) < Fintype.card X ^ n := by
      by_contra! le
      have ge := sum_le_sum (s := univ) (fun c _ => le.trans (hw.1 c))
      rw [sum_const,card_univ] at ge
      exact h.not_ge ge
    exact (congrArg F split).trans (ih _ _ hw.2 small)

end OARankStep119
#print axioms OARankStep119.greedy_exists
#print axioms OARankStep119.greedy_zero

namespace OARankStep119
variable {H Q T : Type} {E : T → Type} [Field Q] [Fintype T]
    (α : ∀ j, E j ↪ H) (target : T → ℕ)
    (S : ∀ j, Space (E j) Q)

def miss (a r : ℕ) : ℕ := if r = a then 0 else 1

noncomputable def failures {n : ℕ} (tests : T → Fin n → Bool) (x : Fin n → H → Q) :=
  ∑ j, miss (target j) (finrank Q (finish (α j) n (tests j) (S j) x))

noncomputable def next {n : ℕ} (tests : T → Fin (n+1) → Bool) (c : H → Q)
    (j : T) : Space (E j) Q := if tests j 0 then step (S j) (c ∘ α j) else S j

theorem residual_failures {n : ℕ} (tests : T → Fin (n+1) → Bool) (c : H → Q) :
    residual (failures α target S tests) c =
      failures α target (next α S tests c) (fun j i => tests j i.succ) := by
  funext x
  unfold residual failures
  refine sum_congr rfl fun j _ => ?_
  rw [finish,head_prepend,show (fun i => prepend c x i.succ) = x from funext (tail_prepend c x)]
  rfl

variable [Fintype Q] [Fintype H] [∀ j, Fintype (E j)]

/-- Numerator of the conditional expected number of failed rank tests.
Only the current dimensions and the remaining column selections enter. -/
noncomputable def potential {n : ℕ} (tests : T → Fin n → Bool) :=
  ∑ j, future (Fintype.card Q) (Fintype.card H) (Fintype.card (E j))
    (miss (target j)) n (tests j) (finrank Q (S j))

variable [DecidableEq H] [∀ j, DecidableEq (E j)]

theorem failures_sum {n : ℕ} (tests : T → Fin n → Bool) :
    (∑ x, failures α target S tests x) = potential (H := H) target S tests := by
  unfold failures potential
  rw [sum_comm]
  exact sum_congr rfl fun j _ => exact_recurrence (α j) _ _ _ _

theorem residual_sum {n : ℕ} (tests : T → Fin (n+1) → Bool) (c : H → Q) :
    (∑ x, residual (failures α target S tests) c x) =
      potential (H := H) target (next α S tests c) (fun j i => tests j i.succ) := by
  rw [residual_failures,failures_sum]

theorem greedy_rank {n : ℕ} (tests : T → Fin n → Bool)
    (h : potential (H := H) target S tests < Fintype.card (H → Q) ^ n)
    (x : Fin n → H → Q) (hx : Greedy n (failures α target S tests) x) :
    ∀ j, finrank Q (finish (α j) n (tests j) (S j) x) = target j := by
  have e := greedy_zero _ _ x hx (by rw [failures_sum]; exact h)
  unfold failures at e
  intro j
  have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e j (mem_univ _)
  simpa [miss] using z

theorem greedy_matrix {n : ℕ} (tests : T → Fin n → Bool)
    (h : potential (Q := Q) (H := H) target (fun j => (⊥ : Space (E j) Q)) tests <
      Fintype.card (H → Q) ^ n) :
    ∃ x : Fin n → H → Q,
      Greedy n (failures α target (fun _ => ⊥) tests) x ∧
      ∀ j, (Matrix.of (fun (e : E j) (i : {i // tests j i = true}) =>
        x i.val (α j e))).rank = target j := by
  obtain ⟨x,hx⟩ := greedy_exists n (failures (Q := Q) α target (fun _ => ⊥) tests)
  refine ⟨x,hx,fun j => ?_⟩
  exact (finish_matrix (α j) n (tests j) x).trans (greedy_rank α target _ tests h x hx j)

end OARankStep119
#print axioms OARankStep119.residual_failures
#print axioms OARankStep119.failures_sum
#print axioms OARankStep119.residual_sum
#print axioms OARankStep119.greedy_rank
#print axioms OARankStep119.greedy_matrix

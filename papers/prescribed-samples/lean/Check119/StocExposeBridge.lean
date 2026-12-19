import Check119.StocExpose
namespace StocExpose119
open Finset

variable {m : ℕ} {ι Q D : Type} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]

omit [Fintype Q] in
theorem unique_on (A B : State m Q D → ℕ) (ha : Harmonic A) (hb : Harmonic B)
    (agree : ∀ f, A (full f) = B (full f)) (l : List (Index m Q)) (s : State m Q D)
    (hs : ∀ e : Index m Q, s e.1 e.2 = none → e ∈ l) : A s = B s := by
  induction l generalizing s with
  | nil =>
    have e : full (fill s 0) = s := by
      funext i q
      unfold full fill
      cases a : s i q with
      | some _ => rfl
      | none => exact (List.not_mem_nil (hs (i,q) a)).elim
    exact (congrArg A e).symm.trans ((agree _).trans (congrArg B e))
  | cons e l ih =>
    by_cases z : s e.1 e.2 = none
    · apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α:=D))
      rw [← ha s e z,← hb s e z]
      apply sum_congr rfl
      intro d _
      apply ih
      intro a h
      by_cases r : a = e
      · subst a; simp [put] at h
      simp only [put,Prod.mk.eta,if_neg r] at h
      exact (List.mem_cons.mp (hs a h)).resolve_left r
    apply ih
    intro a h
    exact (List.mem_cons.mp (hs a h)).resolve_left (by rintro rfl; contradiction)

omit [Fintype Q] [DecidableEq D] [AddCommGroup D] in
theorem scale_harmonic (A : State m Q D → ℕ) (ha : Harmonic A) (w : ℕ) :
    Harmonic (fun s => w * A s) := by
  intro s e fresh
  rw [← mul_sum,ha s e fresh,mul_left_comm]

theorem exact_score (A : State m Q D → ℕ) (ha : Harmonic A)
    (c : Table m Q D → ℕ) (w : ℕ) (agree : ∀ f, A (full f) = w * c f)
    (s : State m Q D) :
    Fintype.card (Table m Q D) * A s = w * avg c s := by
  apply unique_on _ _ (scale_harmonic _ ha _) (scale_harmonic _ (avg_harmonic c) _)
    _ univ.toList _ (by simp)
  intro f
  rw [agree]
  change _ = w * ∑ _ : Table m Q D, c f
  rw [sum_const,card_univ,smul_eq_mul,mul_left_comm]

theorem fast (bad : ι → Table m Q D → Prop) [∀ i,DecidablePred (bad i)]
    (A : State m Q D → ℕ) (ha : Harmonic A) (w : ℕ) (hw : 0 < w)
    (agree : ∀ f, A (full f) = w * cost bad f)
    (labels : List D) (all : ∀ d,d ∈ labels) (l : List (Index m Q)) (cover : ∀ e,e ∈ l)
    (h : (∑ i, ((univ.filter (bad i)).card : ℝ)) < (Fintype.card (Table m Q D) : ℝ)) :
    ∀ i, ¬ bad i (construct A labels l) := by
  have lt : A start < w := by
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card (Table m Q D))
    rw [exact_score A ha (cost bad) w agree start,mul_comm _ w]
    exact Nat.mul_lt_mul_of_pos_left (start_lt bad h) hw
  have le := (construct_le A labels all ha l cover).trans_lt lt
  rw [agree] at le
  exact safe bad _ (Nat.lt_of_mul_lt_mul_left (by simpa using le : w * _ < w * 1))

end StocExpose119
#print axioms StocExpose119.unique_on
#print axioms StocExpose119.exact_score
#print axioms StocExpose119.fast

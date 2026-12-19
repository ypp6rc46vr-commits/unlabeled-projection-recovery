import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pi.Basic
open Finset
namespace StocExpose119

abbrev Table (m : ℕ) (Q D : Type) := Fin m → Q → D
abbrev State (m : ℕ) (Q D : Type) := Table m Q (Option D)
abbrev Index (m : ℕ) (Q : Type) := Fin m × Q
variable {m : ℕ} {ι Q D : Type} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]

def put (s : State m Q D) (e : Index m Q) (d : D) : State m Q D :=
  fun i q => if (i,q) = e then some d else s i q

def fill (s : State m Q D) (f : Table m Q D) : Table m Q D :=
  fun i q => (s i q).getD (f i q)

def full (f : Table m Q D) : State m Q D := fun i q => some (f i q)
def start : State m Q D := fun _ _ => none

def Harmonic (A : State m Q D → ℕ) : Prop :=
  ∀ s e, s e.1 e.2 = none → ∑ d, A (put s e d) = Fintype.card D * A s

def avg (c : Table m Q D → ℕ) (s : State m Q D) := ∑ f, c (fill s f)

omit [DecidableEq D] in
theorem avg_harmonic (c : Table m Q D → ℕ) : Harmonic (avg c) := by
  rintro s ⟨i,q⟩ hs
  let δ (d : D) : Table m Q D := fun b x => if (b,x) = (i,q) then d else 0
  have swap (f : Table m Q D) (d : D) :
      fill (put s (i,q) ((Equiv.addLeft (f i q)) d)) f =
        fill s ((Equiv.addRight (δ d)) f) := by
    funext b x
    by_cases h : (b,x) = (i,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      change s b x = none at hs
      simp [fill,put,hs,δ]
    have no : ¬(b = i ∧ x = q) := by simpa using h
    simp [fill,put,no,δ]
  unfold avg
  rw [sum_comm]
  calc
    _ = ∑ f : Table m Q D, ∑ d, c (fill s ((Equiv.addRight (δ d)) f)) := by
      refine sum_congr rfl fun f _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft (f i q))]
      simp only [swap]
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp _ (fun f => c (fill s f)),sum_const,card_univ,smul_eq_mul]

def choose (labels : List D) (f : D → ℕ) : D := (labels.argmin f).getD 0

omit [Fintype D] [DecidableEq D] in
theorem choose_min (labels : List D) (all : ∀ d,d ∈ labels) (f : D → ℕ) (d : D) :
    f (choose labels f) ≤ f d := by
  unfold choose
  cases e : labels.argmin f with
  | none => have := all d; simp [List.argmin_eq_none.mp e] at this
  | some a => exact le_of_not_gt (List.not_lt_of_mem_argmin (all d) (show a ∈ labels.argmin f from e))

def solve (A : State m Q D → ℕ) (labels : List D) :
    List (Index m Q) → State m Q D → State m Q D
  | [], s => s
  | e :: l,s =>
    if s e.1 e.2 = none then
      let d := choose labels (fun d => A (put s e d))
      solve A labels l (put s e d)
    else solve A labels l s

omit [Fintype Q] in
theorem solve_spec (A : State m Q D → ℕ) (labels : List D) (all : ∀ d,d ∈ labels)
    (ha : Harmonic A) (l : List (Index m Q)) (s : State m Q D) :
    let z := solve A labels l s
    A z ≤ A s ∧ ∀ e : Index m Q, z e.1 e.2 = none → s e.1 e.2 = none ∧ e ∉ l := by
  induction l generalizing s with
  | nil => simp [solve]
  | cons e l ih =>
    dsimp only
    rw [solve]
    split
    next blank =>
      let d := choose labels (fun d => A (put s e d))
      have le : A (put s e d) ≤ A s := by
        apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=D))
        rw [← ha s e blank,← smul_eq_mul,← card_univ,← sum_const]
        exact sum_le_sum fun a _ => choose_min labels all (fun d => A (put s e d)) a
      obtain ⟨lh,miss⟩ := ih (put s e d)
      refine ⟨lh.trans le,fun a h => ?_⟩
      obtain ⟨w,z⟩ := miss a h
      by_cases eq : a = e
      · subst a; simp [put] at w
      simp [put,eq] at w
      exact ⟨w,by simp [eq,z]⟩
    next used =>
      obtain ⟨lh,miss⟩ := ih s
      refine ⟨lh,fun a h => ?_⟩
      obtain ⟨w,z⟩ := miss a h
      have ne : a ≠ e := by rintro rfl; contradiction
      exact ⟨w,by simp [ne,z]⟩


def construct (A : State m Q D → ℕ) (labels : List D) (l : List (Index m Q)) :=
  fill (solve A labels l start) 0

omit [Fintype Q] in
theorem construct_le (A : State m Q D → ℕ) (labels : List D) (all : ∀ d,d ∈ labels)
    (ha : Harmonic A) (l : List (Index m Q)) (cover : ∀ e,e ∈ l) :
    A (full (construct A labels l)) ≤ A start := by
  obtain ⟨le,h⟩ := solve_spec A labels all ha l start
  have fin : full (construct A labels l) = solve A labels l start := by
    funext i q
    unfold full construct fill
    cases e : solve A labels l start i q with
    | some d => rfl
    | none => exact ((h (i,q) e).2 (cover _)).elim
  rw [fin]
  exact le

variable (bad : ι → Table m Q D → Prop) [∀ i,DecidablePred (bad i)]
def cost (f : Table m Q D) := ∑ i, if bad i f then 1 else 0

omit [DecidableEq D] [AddCommGroup D] in
theorem avg_start :
    avg (cost bad) start = ∑ i,(univ.filter (bad i)).card := by
  unfold avg cost
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) (bad i) univ)

omit [DecidableEq D] [AddCommGroup D] in
theorem start_lt
    (h : (∑ i, ((univ.filter (bad i)).card : ℝ)) < (Fintype.card (Table m Q D) : ℝ)) :
    avg (cost bad) start < Fintype.card (Table m Q D) := by
  rw [avg_start]
  exact_mod_cast h

omit [DecidableEq Q] [Fintype Q] [Fintype D] [DecidableEq D] [AddCommGroup D] in
theorem safe (f : Table m Q D) (h : cost bad f < 1) : ∀ i, ¬ bad i f := by
  intro i hit
  have le := single_le_sum (f:=fun a => if bad a f then (1:ℕ) else 0)
    (fun a _ => Nat.zero_le _) (mem_univ i)
  simp only [if_pos hit] at le
  exact h.not_ge le

theorem avoid_spec (labels : List D) (all : ∀ d,d ∈ labels)
    (l : List (Index m Q)) (cover : ∀ e,e ∈ l)
    (h : (∑ i, ((univ.filter (bad i)).card : ℝ)) < (Fintype.card (Table m Q D) : ℝ)) :
    ∀ i, ¬ bad i (construct (avg (cost bad)) labels l) := by
  have lt := (construct_le _ labels all (avg_harmonic (cost bad)) l cover).trans_lt (start_lt bad h)
  generalize construct (avg (cost bad)) labels l = f at *
  apply safe bad
  have eq : avg (cost bad) (full f) = Fintype.card (Table m Q D) * cost bad f := by
    change (∑ _ : Table m Q D, cost bad f) = _
    simp
  rw [eq] at lt
  exact Nat.lt_of_mul_lt_mul_left (by simpa using lt :
    Fintype.card (Table m Q D) * cost bad f < Fintype.card (Table m Q D) * 1)

theorem avoid
    (h : (∑ i, ((univ.filter (bad i)).card : ℝ)) < (Fintype.card (Fin m → Q → D) : ℝ)) :
    ∃ f, ∀ i, ¬ bad i f :=
  ⟨_,avoid_spec bad (univ.toList) (by simp) univ.toList (by simp) h⟩

end StocExpose119
#print axioms StocExpose119.avg_harmonic
#print axioms StocExpose119.choose_min
#print axioms StocExpose119.solve_spec
#print axioms StocExpose119.construct_le
#print axioms StocExpose119.avg_start
#print axioms StocExpose119.start_lt
#print axioms StocExpose119.safe
#print axioms StocExpose119.avoid_spec
#print axioms StocExpose119.avoid

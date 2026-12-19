import Check119.OARankDPSelect

open OARankStep119 Module
namespace OARankDP119

structure Machine (E Q σ : Type) where
  nil : σ
  push : σ → (E → Q) → σ
  rank : σ → ℕ

structure Valid {E Q σ : Type} [Field Q] (m : Machine E Q σ) where
  Rep : σ → Space E Q → Prop
  nil : Rep m.nil ⊥
  push : ∀ s S, Rep s S → ∀ v, Rep (m.push s v) (step S v)
  rank : ∀ s S, Rep s S → m.rank s = finrank Q S

variable {H T Q : Type} {E σ : T → Type}
  (α : ∀ j, E j ↪ H) (m : ∀ j, Machine (E j) Q (σ j))

def advance {n : ℕ} (tests : T → Fin (n+1) → Bool) (s : ∀ j, σ j) (c : H → Q)
    (j : T) : σ j :=
  if tests j 0 then (m j).push (s j) (c ∘ α j) else s j

variable [Fintype Q] [Fintype H] [∀ j, Fintype (E j)]
  (target : T → ℕ) (ts : List T) (x : H → Q) (xs : List (H → Q))

def cached {n : ℕ} (tests : T → Fin (n+1) → Bool) :=
  tables (Fintype.card Q) (Fintype.card H) (fun j => Fintype.card (E j))
    target (fun j => List.ofFn (fun i : Fin n => tests j i.succ)) ts

def grade {n : ℕ} (tests : T → Fin (n+1) → Bool) (s : ∀ j, σ j)
    (d : List (T × Row)) (c : H → Q) :=
  score d (fun j => (m j).rank (advance α m tests s c j))

def pick {n : ℕ} (tests : T → Fin (n+1) → Bool) (s : ∀ j, σ j) : Choice (H → Q) :=
  let d := cached (Q := Q) (H := H) (E := E) target ts tests
  firstMin (grade α m tests s d) x xs

def choose : (n : ℕ) → (T → Fin n → Bool) → (∀ j, σ j) → Fin n → H → Q
  | 0, _, _ => Fin.elim0
  | n+1, tests, s =>
    let c := (pick α m target ts x xs tests s).item
    let t := advance α m tests s c
    let w := choose n (fun j i => tests j i.succ) t
    prepend c w

variable [Field Q] [Fintype T] [DecidableEq H] [∀ j, DecidableEq (E j)]
    (ok : ∀ j, Valid (m j)) (hts : Complete ts) (cover : ∀ c, c ∈ x :: xs)

omit [Fintype Q] [Fintype H] [∀ j, Fintype (E j)] [Fintype T] [DecidableEq H]
  [∀ j, DecidableEq (E j)] in
theorem advance_rep {n : ℕ} (tests : T → Fin (n+1) → Bool)
    (s : ∀ j, σ j) (S : ∀ j, Space (E j) Q) (hs : ∀ j, (ok j).Rep (s j) (S j)) (c : H → Q) :
    ∀ j, (ok j).Rep (advance α m tests s c j) (OARankStep119.next α S tests c j) := by
  intro j
  unfold advance OARankStep119.next
  split
  · exact (ok j).push _ _ (hs j) _
  · exact hs j

include hts in
theorem grade_eq {n : ℕ} (tests : T → Fin (n+1) → Bool)
    (s : ∀ j, σ j) (S : ∀ j, Space (E j) Q) (hs : ∀ j, (ok j).Rep (s j) (S j))
    (c : H → Q) :
    grade α m tests s (cached (Q := Q) (H := H) (E := E) target ts tests) c =
      ∑ y, residual (failures α target S tests) c y := by
  rw [residual_sum]
  exact score_potential α _ _ _ _ ts hts _
    (fun j => (ok j).rank _ _ (advance_rep α m ok tests s S hs c j))

include hts cover in
theorem choose_greedy (n : ℕ) (tests : T → Fin n → Bool) (s : ∀ j, σ j)
    (S : ∀ j, Space (E j) Q) (hs : ∀ j, (ok j).Rep (s j) (S j)) :
    Greedy n (failures α target S tests) (choose α m target ts x xs n tests s) := by
  induction n generalizing S s with
  | zero => rw [Greedy]; trivial
  | succ n ih =>
    let r := pick α m target ts x xs tests s
    let w := choose α m target ts x xs n (fun j i => tests j i.succ)
      (advance α m tests s r.item)
    rw [choose,Greedy,head_prepend]
    constructor
    · intro c
      rw [← grade_eq α m target ts ok hts tests s S hs,
        ← grade_eq α m target ts ok hts tests s S hs]
      let cost := grade α m tests s (cached (Q := Q) (H := H) (E := E) target ts tests)
      obtain ⟨eq,_,le,_⟩ := firstMin_exact cost x xs
      exact eq.symm.le.trans (le c (cover c))
    · rw [residual_failures,show (fun i => prepend r.item w i.succ) = w from
        funext (tail_prepend _ _)]
      exact ih _ _ _ (advance_rep α m ok tests s S hs r.item)

include ok hts cover in
theorem choose_matrix (n : ℕ) (tests : T → Fin n → Bool)
    (h : potential (Q := Q) (H := H) target (fun j => (⊥ : Space (E j) Q)) tests <
      Fintype.card (H → Q) ^ n) :
    let w := choose α m target ts x xs n tests (fun j => (m j).nil)
    ∀ j, (Matrix.of (fun (e : E j) (i : {i // tests j i = true}) =>
      w i.val (α j e))).rank = target j := by
  intro w j
  have g := choose_greedy α m target ts x xs ok hts cover n tests _ _ (fun k => (ok k).nil)
  exact (finish_matrix (α j) n (tests j) w).trans (greedy_rank α target _ tests h w g j)

end OARankDP119
#print axioms OARankDP119.advance_rep
#print axioms OARankDP119.grade_eq
#print axioms OARankDP119.choose_greedy
#print axioms OARankDP119.choose_matrix

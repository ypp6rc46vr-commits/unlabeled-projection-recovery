import Check119.StocExposeWork
namespace StocExpose119
open Finset

variable {m : ℕ} {ι Q D : Type}

def best (f : D → ℕ × ℕ) : List D → Option (D × ℕ) × ℕ
  | [] => (none,0)
  | d :: l =>
    let rem := best f l
    let z := f d
    let w := match rem.1 with
      | none => some (d,z.1)
      | some (a,x) => if x < z.1 then some (a,x) else some (d,z.1)
    (w,rem.2+z.2+1)

theorem best_spec (f : D → ℕ × ℕ) (cost : D → ℕ) (w : ℕ)
    (h : ∀ d,(f d).1 = cost d ∧ (f d).2 ≤ w) (l : List D) :
    (best f l).1 = (l.argmin cost).map (fun d => (d,cost d)) ∧
    (best f l).2 ≤ l.length*(w+1) := by
  induction l with
  | nil => simp [best]
  | cons d l ih =>
    rw [best,List.argmin_cons,List.length_cons,Nat.succ_mul]
    dsimp only
    refine ⟨?_,by have := (h d).2; omega⟩
    rw [ih.1,(h d).1]
    cases l.argmin cost <;> simp
    split <;> rfl

variable [DecidableEq Q] [DecidableEq D] [AddCommGroup D]

def execute (A : State m Q D → ℕ × ℕ) (labels : List D) :
    List (Index m Q) → State m Q D → State m Q D × ℕ
  | [], s => (s,0)
  | e :: l,s =>
    if s e.1 e.2 = none then
      let y := best (fun d => A (put s e d)) labels
      let d := (y.1.map Prod.fst).getD 0
      let z := execute A labels l (put s e d)
      (z.1,z.2 + y.2 + 1)
    else
      let z := execute A labels l s
      (z.1,z.2+1)

theorem execute_spec (A : State m Q D → ℕ × ℕ) (c : State m Q D → ℕ)
    (w : ℕ) (h : ∀ s,(A s).1 = c s ∧ (A s).2 ≤ w)
    (labels : List D) (l : List (Index m Q)) (s : State m Q D) :
    (execute A labels l s).1 = solve c labels l s ∧
    (execute A labels l s).2 ≤ l.length * (labels.length*(w+1)+1) := by
  induction l generalizing s with
  | nil => simp [execute,solve]
  | cons e l ih =>
    rw [execute,solve,List.length_cons,Nat.succ_mul]
    split
    next blank =>
      obtain ⟨eq,le⟩ := best_spec (fun d => A (put s e d)) (fun d => c (put s e d)) w
        (fun d => h (put s e d)) labels
      have de : ((best (fun d => A (put s e d)) labels).1.map Prod.fst).getD 0 =
          choose labels (fun d => c (put s e d)) := by
        rw [eq,choose]
        cases labels.argmin (fun d => c (put s e d)) <;> rfl
      dsimp only
      rw [de]
      refine ⟨(ih _).1,?_⟩
      rw [Nat.add_assoc]
      exact Nat.add_le_add (ih _).2 (Nat.succ_le_succ le)
    next =>
      dsimp only
      exact ⟨(ih s).1,Nat.add_le_add (ih s).2 (Nat.succ_pos _)⟩

variable [Fintype ι] [Fintype D]
  (a b : ι → Fin m → D) (u v : ι → Fin m → Q) (reject : ι → ℕ → Bool)

def run (labels : List D) (l : List (Index m Q)) : Table m Q D × ℕ :=
  let z := execute (fun s => sumMeter univ (fun i => rated (a i) (b i) (u i) (v i) (reject i) s))
    labels l start
  (fill z.1 0,z.2)

def budget (m events labels entries : ℕ) :=
  entries * (labels * (events * (bound m + 1) + 1) + 1)

theorem run_eq (labels : List D) (l : List (Index m Q)) :
    (run a b u v reject labels l).1 =
      construct (fun s => ∑ i, score (a i) (b i) (u i) (v i) (reject i) s) labels l ∧
    (run a b u v reject labels l).2 ≤ budget m (Fintype.card ι) labels.length l.length := by
  have spec := execute_spec
    (fun s => sumMeter univ (fun i => rated (a i) (b i) (u i) (v i) (reject i) s))
    (fun s => ∑ i, score (a i) (b i) (u i) (v i) (reject i) s)
    (Fintype.card ι*(bound m+1)) (by
      intro s
      rw [sum_value]
      refine ⟨sum_congr rfl (fun i _ => (rated_spec _ _ _ _ _ _).1),?_⟩
      rw [← card_univ]
      exact sum_work _ _ _ (fun i _ => (rated_spec _ _ _ _ _ _).2)) labels l start
  exact ⟨congrArg (fun s => fill s 0) spec.1,spec.2⟩

theorem verified [Fintype Q] (labels : List D) (all : ∀ d,d ∈ labels)
    (l : List (Index m Q)) (cover : ∀ e,e ∈ l)
    (h : (∑ i, ((univ.filter (badPair (a i) (b i) (u i) (v i) (reject i))).card : ℝ)) <
      (Fintype.card (Table m Q D) : ℝ)) :
    let z := run a b u v reject labels l
    (∀ i, ¬badPair (a i) (b i) (u i) (v i) (reject i) z.1) ∧
    z.2 ≤ budget m (Fintype.card ι) labels.length l.length := by
  obtain ⟨eq,le⟩ := run_eq a b u v reject labels l
  refine ⟨?_,le⟩
  rw [eq]
  exact fast_pairs a b u v reject labels all l cover h
end StocExpose119
#print axioms StocExpose119.best_spec
#print axioms StocExpose119.execute_spec
#print axioms StocExpose119.run_eq
#print axioms StocExpose119.verified

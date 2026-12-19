import Check119.OAFullWork
import Check119.OAFallbackGreedy

namespace OAStored119
open Finset Function Matrix OAUniform119 OARankDP119 OARankStep119 OAEnumerate119
open OAFallback119

section Fallback
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m k : ℕ}

/-- Materialize the selected column before reading it in later spans. -/
structure Bank (K : Type) (m k : ℕ) where
  cols : Fin m → Fin k → K
  count : ℕ

def fill (t : ℕ) (L : List (Fin k → K)) : List (Fin m) → Bank K m k
  | [] => ⟨0,0⟩
  | i :: tail =>
    let z := fill t L tail
    let v := Vector.ofFn (firstFree t z.cols L)
    ⟨Function.update z.cols i (fun j => v[j]),z.count+1⟩

theorem fill_eq (t : ℕ) (L : List (Fin k → K)) (l : List (Fin m)) :
    (fill t L l).cols = greedy t L l ∧ (fill t L l).count = l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [fill,greedy,ih.1,ih.2,List.length_cons,Fin.getElem_fin,Vector.getElem_ofFn,and_self]

def component (m t R : ℕ) (L : List (Fin (2*t) → K)) : Finset (Fin m → K) :=
  if Fintype.card K ≤ 3*R then univ else
    let z := fill t L (List.finRange m)
    univ.image (encode (Matrix.of fun i j => z.cols j i))

theorem component_eq (m t R : ℕ) (L : List (Fin (2*t) → K)) :
    component m t R L = greedyRows m t R L := by
  simp only [component,greedyRows,(fill_eq t L (List.finRange m)).1,greedyMatrix]
end Fallback

section Columns
variable {H T Q : Type} {E : T → Type} [Field Q] [DecidableEq Q] [Fintype Q]
  [Fintype H] [∀ j,Fintype (E j)] [∀ j,LinearOrder (E j)]
  (α : ∀ j, E j ↪ H) (target : T → ℕ) (ts : List T) (x : H → Q) (xs : List (H → Q))

structure Data (H Q : Type) (n : ℕ) where
  cols : Fin n → H → Q
  count : ℕ

def store : (n : ℕ) → (T → Fin n → Bool) → (∀ j,OARankElim119.State (E j) Q) → Data H Q n
  | 0,_,_ => ⟨Fin.elim0,0⟩
  | n+1, tests, s =>
    let m := fun j => echelon (E j) Q
    let c := (pick α m target ts x xs tests s).item
    let z := store n (fun j i => tests j i.succ) (advance α m tests s c)
    ⟨prepend c z.cols,z.count+1⟩

theorem store_eq (n : ℕ) (tests : T → Fin n → Bool) (s : ∀ j,OARankElim119.State (E j) Q) :
    let z := store α target ts x xs n tests s
    z.cols = OARankDP119.choose α (fun j => echelon (E j) Q) target ts x xs n tests s ∧ z.count = n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    dsimp only
    rw [store,OARankDP119.choose]
    simp only [(ih _ _).1,(ih _ _).2,and_self]

def assemble (n : ℕ) (tests : T → Fin n → Bool) :=
  store α target ts x xs n tests (fun _ => [])

theorem assemble_eq (n : ℕ) (tests : T → Fin n → Bool) :
    (assemble α target ts x xs n tests).cols = matrix α target ts x xs n tests :=
  (store_eq _ _ _ _ _ _ _ _).1
end Columns

variable {P Q : Type} [Fintype P] [DecidableEq P]
  (K : P → Type) [∀ p,Field (K p)] [∀ p,Fintype (K p)] [∀ p,DecidableEq (K p)]
  [Field Q] [Fintype Q] [DecidableEq Q]
  (eq : Q ≃ Fin (Fintype.card Q)) (ek : ∀ p, K p ≃ Fin (Fintype.card (K p)))

def backup (m t : ℕ) :=
  OAFallback119.combine K (fun p => component m t (m/t+1) (vectors (ek p) (2*t)))

theorem backup_eq (m t : ℕ) :
    backup K ek m t = buildRows K m t (m/t+1) (fun p => vectors (ek p) (2*t)) := by
  simp only [backup,component_eq,buildRows]

def big (m t : ℕ) := assemble (outerRows (m:=m) (t:=t)) outerGoal (tests m t (8*t))
    0 (vectors eq (4*t)) m computableOuterCols

def little (t : ℕ) := assemble (fun _ : Seed t => Embedding.refl (Fin (18*t))) seedGoal
    (tests (128*t) t (112*t)) 0 (vectors eq (18*t)) _ computableSeedCols

theorem big_eq (m t : ℕ) :
    (Matrix.of fun i j => (big eq m t).cols j i) = selectedOuter eq m t := by
  simp only [big,assemble_eq,selectedOuter,outerData]

theorem little_eq (t : ℕ) :
    (Matrix.of fun i j => (little eq t).cols (finSumFinEquiv j) i) = selectedSeed eq t := by
  simp only [little,assemble_eq,selectedSeed,seedData]

end OAStored119

namespace OAStored119
open OAEnumerate119 OARankStep119 OAExecutable119

variable {P : Type} [DecidableEq P] {B : P → Type}

structure Pool (P : Type) (B : P → Type) where
  val : ∀ p, B p
  count : ℕ

def gather (blank f : ∀ p, B p) : List P → Pool P B
  | [] => ⟨blank,0⟩
  | p :: l =>
    let z := gather blank f l
    let item := f p
    ⟨Function.update z.val p item,z.count+1⟩

theorem gather_eq (blank f : ∀ p, B p) (ps : List P) (cov : ∀ p,p ∈ ps) :
    (gather blank f ps).val = f := by
  funext p
  specialize cov p
  induction ps with
  | nil => simp at cov
  | cons i l ih =>
    rw [gather]
    by_cases e : p = i
    · subst i
      simp
    · simpa [e] using ih (by simpa [e] using cov)

variable {Q : Type} [Fintype P]
  (K : P → Type) [∀ p,Field (K p)] [∀ p,Fintype (K p)] [∀ p,DecidableEq (K p)]
  [Field Q] [Fintype Q] [DecidableEq Q]
  (eq : Q ≃ Fin (Fintype.card Q)) (ek : ∀ p, K p ≃ Fin (Fintype.card (K p)))
  (ed : (∀ p,K p) ≃ Fin (Fintype.card (∀ p,K p)))
  (hd : Fintype.card (∀ p,K p) ∣ Fintype.card Q - 1)

def held (ps : List P) (m t : ℕ) (ht : 1 ≤ t) (hm : 256*t ≤ m)
    (hq : 16*m^2 < Fintype.card Q*t^2) :=
  let x := big eq m t
  let y := gather (B := fun p => Data (Fin (18*t)) (K p) (128*t+8*t))
    (fun _ => ⟨0,0⟩) (fun p => little (ek p) t) ps
  build K eq ed hd ht (Matrix.of fun i j => x.cols j i)
    (fun p => Matrix.of fun i j => (y.val p).cols (finSumFinEquiv j) i)
    (by dsimp only [x]; rw [big_eq]; exact (checked_outer eq m t ht (by omega) hq).2.2)

theorem held_eq (ps : List P) (cov : ∀ p,p ∈ ps) (m t : ℕ) (ht : 1 ≤ t) (hm : 256*t ≤ m)
    (hq : 16*m^2 < Fintype.card Q*t^2) :
    held K eq ek ed hd ps m t ht hm hq = construct K eq ek ed hd m t ht hm hq := by
  simp only [held,gather_eq _ _ ps cov,big_eq,little_eq,construct]

end OAStored119

#print axioms OAStored119.fill_eq
#print axioms OAStored119.component_eq
#print axioms OAStored119.backup_eq
#print axioms OAStored119.store_eq
#print axioms OAStored119.assemble_eq
#print axioms OAStored119.big_eq
#print axioms OAStored119.little_eq
#print axioms OAStored119.gather_eq
#print axioms OAStored119.held_eq

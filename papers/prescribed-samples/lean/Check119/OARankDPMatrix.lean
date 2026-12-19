import Check119.OARankDPChoose
import Check119.OARankElim

open OARankStep119
namespace OARankDP119

def echelon (E Q : Type) [Field Q] [DecidableEq Q] [Fintype E] [LinearOrder E] :
    Machine E Q (OARankElim119.State E Q) :=
  ⟨OARankElim119.nil,OARankElim119.insert,OARankElim119.rank⟩

def echelon_valid (E Q : Type) [Field Q] [DecidableEq Q] [Fintype E] [LinearOrder E] :
    Valid (echelon E Q) where
  Rep := OARankElim119.Rep
  nil := OARankElim119.Rep.nil
  push := fun _ _ h v => OARankElim119.Rep.insert h v
  rank := fun _ _ h => OARankElim119.Rep.rank h

variable {H T Q : Type} {E : T → Type} [Field Q] [DecidableEq Q] [Fintype Q]
  [Fintype H] [∀ j, Fintype (E j)] [∀ j, LinearOrder (E j)]
  (α : ∀ j, E j ↪ H) (target : T → ℕ) (ts : List T) (x : H → Q) (xs : List (H → Q))

/-- Returns the columns of the matrix in the order in which they were fixed. -/
def matrix (n : ℕ) (tests : T → Fin n → Bool) : Fin n → H → Q :=
  choose α (fun j => echelon (E j) Q) target ts x xs n tests (fun _ => OARankElim119.nil)

variable [Fintype T] [DecidableEq H] (hts : Complete ts) (cover : ∀ c, c ∈ x :: xs)
include hts cover

theorem matrix_greedy (n : ℕ) (tests : T → Fin n → Bool) :
    Greedy n (failures α target (fun _ => ⊥) tests) (matrix α target ts x xs n tests) :=
  choose_greedy α (fun j => echelon (E j) Q) target ts x xs
    (fun j => echelon_valid (E j) Q) hts cover n tests _ _ (fun _ => OARankElim119.Rep.nil)

theorem matrix_correct (n : ℕ) (tests : T → Fin n → Bool)
    (h : potential (Q := Q) (H := H) target (fun j => (⊥ : Space (E j) Q)) tests <
      Fintype.card (H → Q) ^ n) :
    let w := matrix α target ts x xs n tests
    ∀ j, (Matrix.of (fun (e : E j) (i : {i // tests j i = true}) =>
      w i.val (α j e))).rank = target j :=
  choose_matrix α (fun j => echelon (E j) Q) target ts x xs
    (fun j => echelon_valid (E j) Q) hts cover n tests h

end OARankDP119
#print axioms OARankDP119.matrix_greedy
#print axioms OARankDP119.matrix_correct

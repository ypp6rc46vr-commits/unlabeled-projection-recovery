import Check119.OAFastMap
import Check119.OAFastSlotCore
open OAFastSlot119 OADistance119 Finset
namespace OAFastMap119
variable {I Q D U Z : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] (b : I → Q)

abbrev Base (b : I → Q) (D : Type) := ∀ i, {x // x ≠ b i} → D
abbrev Table (b : I → Q) (D : Type) := ∀ i, State {x // x ≠ b i} D

def beginTable (L : Base b D) : Table b D := fun i => State.start (L i)

def fresh (s : Table b D) (e : ImageIndex b) : Prop :=
  ⟨e.val.2,e.property⟩ ∈ (s e.val.1).rem

abbrev ok (s : Table b D) (e : ImageIndex b) (d : D) :=
  (s e.val.1).allow ⟨e.val.2,e.property⟩ d

def changeAt (s : Table b D) (e : ImageIndex b) (d : D) : Table b D :=
  fun i => if h : i = e.val.1 then
    (s i).step ⟨e.val.2,by rw [h]; exact e.property⟩ d else s i

omit [Fintype I] [Fintype Q] in
theorem fresh_change (s : Table b D) (e a : ImageIndex b) (d : D) :
    fresh b (changeAt b s e d) a ↔ a ≠ e ∧ fresh b s a := by
  obtain ⟨⟨i,x⟩,hx⟩ := a
  obtain ⟨⟨j,y⟩,hy⟩ := e
  by_cases h : i = j
  · subst j
    simp [fresh,changeAt]
  simp [fresh,changeAt,h]

variable [Fintype D] [AddCommGroup D] [Fintype U] [Fintype Z] [DecidableEq U]
  (code : U → I → Q) (mask : Z → I → D)

/-- At an eligible position, probability of equality of the two output symbols. -/
def prob (s : Table b D) (p : Pair U Z) (i : I) : ℚ :=
  if h : code p.1.1 i ≠ b i ∧ code p.2.1 i ≠ b i ∧ code p.1.1 i ≠ code p.2.1 i then
    (s i).prob ⟨_,h.1⟩ ⟨_,h.2.1⟩ (mask p.2.2 i - mask p.1.2 i)
  else 0

def value (cols : List I) (s : Table b D) : ℚ :=
  ∑ p ∈ pairs U Z, (calcCoeffs (Fintype.card I / 32) (prob b code mask s p)
    (cols.filter fun i => decide (i ∈ eligible code b p.1.1 p.2.1)))[Fintype.card I / 32]

variable (cols : List I) (labels : List D)

def pick (s : Table b D) (e : ImageIndex b) : Option D :=
  chooseLabel labels (ok b s e) (fun d => value b code mask cols (changeAt b s e d))

def advance (s : Table b D) (e : ImageIndex b) : Table b D :=
  match pick b code mask cols labels s e with
  | some d => changeAt b s e d
  | none => s

def solve (s : Table b D) (l : List (ImageIndex b)) : Table b D :=
  l.foldl (advance b code mask cols labels) s

def read (s : Table b D) (i : I) (x : Q) : D :=
  if h : x ≠ b i then (s i).known ⟨x,h⟩ else 0

/-- Deterministic exposure of every nonexceptional image. The loop keeps one
finite state per column and computes scores using K+1 rational coefficients. -/
def assign (iE : I ≃ Fin (Fintype.card I)) (qE : Q ≃ Fin (Fintype.card Q))
    (dE : D ≃ Fin (Fintype.card D)) (L : Base b D) : I → Q → D :=
  read b (solve b code mask (scan iE) (scan dE) (beginTable b L) (schedule b iE qE))

end OAFastMap119
#print axioms OAFastMap119.fresh_change

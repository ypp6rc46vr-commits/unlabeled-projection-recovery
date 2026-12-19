import Check119.StocIndexSplit
namespace JointUnion119
open StocInput119 StocTilt119 OAUniform119 Finset
variable {m n t h : ℕ} [NeZero n] {I J Q R : Type} [Fintype I] [Fintype J]
  [DecidableEq Q] [DecidableEq R]

def base (X : I → Fin m → Fin n) (Y : J → Fin m → Fin n) : I ⊕ J → Fin m → Fin n :=
  Sum.elim X Y

def label (a : I → Fin m → Q) (b : J → Fin m → R) : I ⊕ J → Fin m → Q ⊕ R :=
  Sum.elim (fun i k => Sum.inl (a i k)) (fun j k => Sum.inr (b j k))

def Ready (t h : ℕ) (X : I → Fin m → Fin n) (a : I → Fin m → Q) :=
  (∀ i j, i ≠ j → 4*h*(univ.filter fun k => a i k = a j k).card ≤ m) ∧
    ∀ f : Fin m → Q → Fin n, Strength t (fun i => shifted (X i) (a i) f)

omit [NeZero n] in
theorem strength_add (X : I → Fin m → Fin n) (Y : J → Fin m → Fin n)
    (x : Strength t X) (y : Strength t Y) : Strength t (base X Y) := by
  intro U hu p
  have u : count (project U (base X Y)) p = count (project U X) p + count (project U Y) p := by
    unfold count
    rw [card_filter,card_filter,card_filter,Fintype.sum_sum_type]
    rfl
  rw [u,Nat.mul_add,x U hu p,y U hu p,Fintype.card_sum]

theorem combine {X : I → Fin m → Fin n} {Y : J → Fin m → Fin n}
    {a : I → Fin m → Q} {b : J → Fin m → R}
    (x : Ready t h X a) (y : Ready t h Y b) :
    Ready t h (base X Y) (label a b) := by
  constructor
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [label] using x.1 i j (fun e => hij (congrArg Sum.inl e))
      | inr j => simp [label]
    | inr i =>
      cases j with
      | inl j => simp [label]
      | inr j => simpa [label] using y.1 i j (fun e => hij (congrArg Sum.inr e))
  · intro f
    have a1 := x.2 (fun k s => f k (.inl s))
    have b1 := y.2 (fun k s => f k (.inr s))
    convert strength_add _ _ a1 b1 using 1
    funext z; cases z <;> rfl

variable [DecidableEq I]

def numbered (e : Fin (Fintype.card I) ≃ I) (X : I → Fin m → Fin n) (a : I → Fin m → Q)
    (f : Fin m → Q → Fin n) := fun i => shifted (X (e i)) (a (e i)) f

theorem finish (hn : 2 ≤ n) (hh : 4 ≤ h) (e : Fin (Fintype.card I) ≃ I)
    (X : I → Fin m → Fin n) (a : I → Fin m → Q)
    (ok : Ready t h X a) (f : Fin m → Q → Fin n)
    (near : ∀ i j, i ≠ j → Near h (shifted (X i) (a i) f) (shifted (X j) (a j) f)) :
    OAAny119.Spec t (numbered e X a f) ∧ StocArrays119.Close h (numbered e X a f) := by
  refine ⟨⟨(simple (by simpa using hn : 2 ≤ Fintype.card (Fin n)) hh near).comp e.injective,?_⟩,
    fun i j ne => near _ _ (e.injective.ne ne)⟩
  intro U hu p
  refine Eq.trans ?_ (ok.2 f U hu p)
  congr 1
  apply card_equiv e
  intro i
  simp only [mem_filter,mem_univ,true_and]
  rfl

end JointUnion119
#print axioms JointUnion119.strength_add
#print axioms JointUnion119.combine
#print axioms JointUnion119.finish

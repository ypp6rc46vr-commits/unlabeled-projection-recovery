import Check119.StocExposeTail
namespace StocExpose119
open Finset

def direct (n : ℕ) (r : ℕ → Bool) (m u c : ℕ) :=
  n^(m-u) * ∑ k ∈ range (u+1),
    (u.factorial / (k.factorial * (u-k).factorial)) * (n-1)^(u-k) * (r (c+k)).toNat

theorem direct_eq (n : ℕ) (r : ℕ → Bool) (m u c : ℕ) : direct n r m u c = price n r m u c := by
  unfold direct price tail term
  congr 1
  apply sum_congr rfl
  intro k h
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (mem_range.mp h))]

variable {m : ℕ} {ι Q D : Type} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]

def status (a b : D) (u v : Q) (s : Q → Option D) : Option Bool :=
  if u = v then some (decide (a = b)) else
    match s u,s v with
    | some d,some e => some (decide (a+d = b+e))
    | _,_ => none

def free (o : Option Bool) := if o = none then 1 else 0
def hits (o : Option Bool) := if o = some true then 1 else 0

variable (a b : Fin m → D) (u v : Fin m → Q) (reject : ℕ → Bool)
def badPair (f : Table m Q D) : Prop :=
  reject ((univ.filter fun i => a i + f i (u i) = b i + f i (v i)).card) = true
instance (f : Table m Q D) : Decidable (badPair a b u v reject f) := by
  unfold badPair; infer_instance

def flags (s : State m Q D) (i : Fin m) := status (a i) (b i) (u i) (v i) (s i)
def score (s : State m Q D) :=
  direct (Fintype.card D) reject m (∑ i,free (flags a b u v s i)) (∑ i,hits (flags a b u v s i))

omit [Fintype Q] in
theorem score_full (f : Table m Q D) :
    score a b u v reject (full f) =
      Fintype.card D ^ m * (if badPair a b u v reject f then 1 else 0) := by
  have eq (i : Fin m) : flags a b u v (full f) i =
      some (decide (a i + f i (u i) = b i + f i (v i))) := by
    by_cases e : u i = v i <;> simp [flags,status,full,e]
  simp only [score,direct_eq,eq,free,hits,Option.some.injEq,reduceCtorEq,decide_eq_true_eq,
    if_false,sum_const_zero,sum_boole,Nat.cast_id]
  unfold badPair
  simp [price,tail,term,Bool.toNat]
  cases e : reject ((univ.filter fun i => a i + f i (u i) = b i + f i (v i)).card) <;> simp

end StocExpose119
#print axioms StocExpose119.direct_eq
#print axioms StocExpose119.score_full

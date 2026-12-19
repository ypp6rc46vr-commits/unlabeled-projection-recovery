import Check119.OADistanceDen

namespace OAIntCoeff119
open OADistance119 Finset

/-- Arithmetic operations only. Inputs are already materialized and a
computed value is charged again only if its expression is evaluated again. -/
structure Eval (α : Type) where
  val : α
  ops : ℕ
  peak : ℕ

def lit (a : ℕ) : Eval ℕ := ⟨a,0,a⟩

def op (f : ℕ → ℕ → ℕ) (a b : Eval ℕ) : Eval ℕ :=
  let z := f a.val b.val
  ⟨z,a.ops + b.ops + 1,max (max a.peak b.peak) z⟩

def scale (D : ℕ) (p : ℚ) :=
  op (· * ·) (lit p.num.natAbs) (op (· / ·) (lit D) (lit p.den))

def Good (D : ℕ) (p : ℚ) := p ∈ Set.Icc (0:ℚ) 1 ∧ p.den ∣ D

theorem scale_eq {D : ℕ} {p : ℚ} (h : Good D p) :
    ((scale D p).val : ℚ) = D * p := by
  have e : (p.num.natAbs : ℚ) = p.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h.1.1)]
  have a : ((D / p.den : ℕ) : ℚ) * p.den = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel h.2
  have b : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_ne_zero
  change ((p.num.natAbs * (D/p.den) : ℕ) : ℚ) = _
  rw [Nat.cast_mul,e,← a]
  calc
    _ = ((D / p.den : ℕ) : ℚ) * p.den * ((p.num:ℚ) / p.den) := by
      rw [mul_assoc,mul_div_cancel₀ _ b,mul_comm]
    _ = _ := by rw [Rat.num_div_den]

theorem scale_bound {D : ℕ} {p : ℚ} (hd : 0 < D) (h : Good D p) :
    (scale D p).val ≤ D ∧ (scale D p).peak ≤ D := by
  have z : (scale D p).val ≤ D := by
    apply Nat.cast_le (α := ℚ) |>.mp
    rw [scale_eq h]
    exact mul_le_of_le_one_right (by positivity) h.1.2
  have pd := Nat.le_of_dvd hd h.2
  have pa : p.num.natAbs ≤ D :=
    (Nat.le_mul_of_pos_right _ (Nat.div_pos pd p.den_pos)).trans z
  refine ⟨z, max_le (max_le pa (max_le (max_le le_rfl pd) (Nat.div_le_self _ _))) z⟩

def cell {k : ℕ} (D u : ℕ) (v : Vector ℕ (k+1)) (i : Fin (k+1)) :=
  op (· + ·) (op (· * ·) (lit D) (lit (if i.val = 0 then 0 else v[i.val-1])))
    (op (· * ·) (lit u) (lit v[i]))

def start (k : ℕ) : Eval (Vector ℕ (k+1)) :=
  ⟨Vector.ofFn (fun i => if i.val = 0 then 1 else 0),0,1⟩

def step {k : ℕ} (D : ℕ) (p : ℚ) (v : Eval (Vector ℕ (k+1))) : Eval (Vector ℕ (k+1)) :=
  let u := scale D p
  let row := Vector.ofFn (cell D u.val v.val)
  ⟨Vector.ofFn (fun i => row[i].val),
    v.ops + u.ops + ∑ i : Fin (k+1), row[i].ops,
    max (max v.peak u.peak) (univ.sup fun i : Fin (k+1) => row[i].peak)⟩

variable {I : Type}
def table (k D : ℕ) (p : I → ℚ) (l : List I) :=
  l.foldr (fun i v => step D (p i) v) (start k)

theorem step_val {k : ℕ} (D : ℕ) (p : ℚ) (v : Eval (Vector ℕ (k+1))) (i : ℕ)
    (hi : i < k+1) :
    (step D p v).val[i] =
      D * (if i = 0 then 0 else v.val[i-1]) + (scale D p).val * v.val[i] := by
  simp [step,cell,op,lit]

theorem correct (k D : ℕ) (p : I → ℚ) (l : List I) (h : ∀ i ∈ l, Good D (p i))
    (j : ℕ) (hj : j < k+1) :
    ((table k D p l).val[j] : ℚ) = (D:ℚ)^l.length * (calcCoeffs k p l)[j] := by
  induction l generalizing j with
  | nil => simp [table,start,calcCoeffs]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp h
    change ((step D (p i) (table k D p l)).val[j] : ℚ) =
      (D:ℚ)^(l.length+1) * (shortStep (p i) (calcCoeffs k p l))[j]
    rw [step_val,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,scale_eq hi,ih hl j hj,pow_succ]
    simp only [shortStep,Vector.getElem_ofFn,Fin.getElem_fin]
    by_cases hz : j = 0
    · simp [hz]; ring
    simp only [hz,if_false,ih hl (j-1) (by omega)]
    ring

theorem ops (k D : ℕ) (p : I → ℚ) (l : List I) :
    (table k D p l).ops = l.length*(2+(k+1)*3) := by
  induction l with
  | nil => simp [table,start]
  | cons i l ih =>
    change (step D (p i) (table k D p l)).ops = _
    have e (u : ℕ) (v : Vector ℕ (k+1)) (j : Fin (k+1)) :
        (cell D u v j).ops = 3 := rfl
    have a : (scale D (p i)).ops = 2 := rfl
    simp only [step, Fin.getElem_fin,Vector.getElem_ofFn,e,a,ih,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,List.length_cons]
    ring
end OAIntCoeff119

namespace OAIntCoeff119
open Finset

def Within {k : ℕ} (v : Eval (Vector ℕ (k+1))) (B : ℕ) :=
    v.peak ≤ B ∧ ∀ j : ℕ, ∀ h : j < k+1, v.val[j] ≤ B

theorem cell_bound {k D u B : ℕ} (hd : 0 < D) (hu : u ≤ D) (hb : 0 < B)
    {v : Eval (Vector ℕ (k+1))} (hv : Within v B) (i : Fin (k+1)) :
    (cell D u v.val i).val ≤ 2*(D*B) ∧ (cell D u v.val i).peak ≤ 2*(D*B) := by
  let x := if i.val = 0 then 0 else v.val[i.val-1]
  have hx : x ≤ B := by unfold x; split; exact Nat.zero_le _; exact hv.2 _ _
  have hy : v.val[i] ≤ B := hv.2 i.val i.isLt
  have a := Nat.mul_le_mul_left D hx
  have b := Nat.mul_le_mul hu hy
  have c : D ≤ D*B := Nat.le_mul_of_pos_right _ hb
  have d : B ≤ D*B := Nat.le_mul_of_pos_left _ hd
  have z : D*x + u*v.val[i] ≤ 2*(D*B) := by omega
  change _ ∧ max (max (max (max D x) (D*x)) (max (max u v.val[i]) (u*v.val[i])))
      (D*x + u*v.val[i]) ≤ _
  exact ⟨z,max_le (by omega) z⟩

theorem step_bound {k D B : ℕ} {p : ℚ} (hd : 0 < D) (hp : Good D p) (hb : 0 < B)
    {v : Eval (Vector ℕ (k+1))} (hv : Within v B) : Within (step D p v) (2*(D*B)) := by
  obtain ⟨hu,hu'⟩ := scale_bound hd hp
  have z := cell_bound hd hu hb hv
  constructor
  · have db : D ≤ D*B := Nat.le_mul_of_pos_right _ hb
    have bb : B ≤ D*B := Nat.le_mul_of_pos_left _ hd
    have ub := hv.1
    rw [step]
    refine max_le (max_le (ub.trans (by omega)) (hu'.trans (by omega))) (Finset.sup_le ?_)
    intro j _
    simpa only [Fin.getElem_fin,Vector.getElem_ofFn] using (z j).2
  · intro j hj
    simp only [step,Fin.getElem_fin,Vector.getElem_ofFn]
    exact (z ⟨j,hj⟩).1

theorem bound {I : Type} (k D : ℕ) (p : I → ℚ) (l : List I)
    (hd : 0 < D) (h : ∀ i ∈ l, Good D (p i)) :
    Within (table k D p l) ((2*D)^l.length) := by
  induction l with
  | nil =>
    simp only [Within,table,List.foldr_nil,start,List.length_nil,pow_zero,Vector.getElem_ofFn]
    exact ⟨le_rfl,fun _ _ => by split <;> omega⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,pow_succ',mul_assoc]
    exact step_bound hd hi (Nat.pow_pos (by omega)) (ih hl)

end OAIntCoeff119
#print axioms OAIntCoeff119.scale_eq
#print axioms OAIntCoeff119.scale_bound
#print axioms OAIntCoeff119.correct
#print axioms OAIntCoeff119.ops
#print axioms OAIntCoeff119.bound

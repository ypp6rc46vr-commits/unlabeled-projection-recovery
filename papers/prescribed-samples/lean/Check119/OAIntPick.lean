import Check119.OAIntMap
namespace OAIntCoeff119

variable {D : Type}

/-- Compare with the stored minimum. No candidate score is recomputed.
One unit is reserved per candidate for the comparison or initialization. -/
def best (f : D → Eval ℕ) : List D → Eval (Option (D × ℕ))
  | [] => ⟨none,0,0⟩
  | d :: l =>
    let t := best f l
    let z := f d
    let w := match t.val with
      | none => some (d,z.val)
      | some (a,x) => if x < z.val then some (a,x) else some (d,z.val)
    ⟨w,t.ops + z.ops + 1,max t.peak z.peak⟩

theorem best_eq (f : D → Eval ℕ) (r : D → ℚ) (c : ℚ) (hc : 0 < c) (l : List D)
    (h : ∀ a ∈ l, ((f a).val:ℚ) = c*r a) :
    (best f l).val = (List.argmin r l).map (fun d => (d,(f d).val)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp h
    rw [best,List.argmin_cons]
    simp only [ih hl]
    cases e : List.argmin r l with
    | none => rfl
    | some a =>
      have z : (f a).val < (f d).val ↔ r a < r d := by
        rw [← Nat.cast_lt (α:=ℚ),hd,hl _ (List.argmin_mem (show a ∈ List.argmin r l from e)),
          mul_lt_mul_iff_right₀ hc]
      simp [z]
      split <;> rfl

theorem best_cost (f : D → Eval ℕ) (l : List D) (w B : ℕ)
    (h : ∀ a ∈ l,(f a).ops ≤ w ∧ (f a).peak ≤ B) :
    (best f l).ops ≤ l.length*(w+1) ∧ (best f l).peak ≤ B := by
  induction l with
  | nil => simp [best]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    simp only [best,List.length_cons,add_mul,one_mul]
    have := ih hl
    omega

open OAFastMap119 OADistance119
variable {I Q U Z : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D] [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (b : I → Q) (code : U → I → Q) (mask : Z → I → D)
  (cols : List I) (labels : List D)

def update (s : Table b D) (e : ImageIndex b) : Eval (Table b D) :=
  let z := best (fun a => points b code mask cols (changeAt b s e a))
    (labels.filter fun a => decide (ok b s e a))
  ⟨match z.val with
    | some (a,_) => changeAt b s e a
    | none => s, z.ops,z.peak⟩

theorem update_eq (h : cols.length ≤ Fintype.card I) {L : Base b D}
    {s : Table b D} (g : OAFastMap119.Good b L s) (e : ImageIndex b) :
    (update b code mask cols labels s e).val = advance b code mask cols labels s e ∧
      OAFastMap119.Good b L (advance b code mask cols labels s e) := by
  let l := labels.filter fun a => decide (ok b s e a)
  let r := fun d => value b code mask cols (changeAt b s e d)
  have hc : (0:ℚ) < (↑(Fintype.card Q).factorial:ℚ)^Fintype.card I :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _
  have eq := best_eq (fun a => points b code mask cols (changeAt b s e a)) r _ hc l
    (fun a ha => points_eq b code mask cols h
      (good_change b L g (of_decide_eq_true (List.mem_filter.mp ha).2)))
  unfold update advance pick chooseLabel
  dsimp only
  rw [eq]
  cases hmin : List.argmin r l with
  | none => exact ⟨rfl,g⟩
  | some a =>
    have hm := List.argmin_mem (show a ∈ List.argmin r l from hmin)
    exact ⟨rfl,good_change b L g (of_decide_eq_true (List.mem_filter.mp hm).2)⟩

end OAIntCoeff119

namespace OAIntCoeff119
open OAFastMap119 OADistance119
variable {I Q U Z D : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D] [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (b : I → Q) (code : U → I → Q) (mask : Z → I → D)
  (cols : List I) (labels : List D)

def loop : List (ImageIndex b) → Table b D → Eval (Table b D)
  | [], s => ⟨s,0,0⟩
  | e :: l, s =>
    let y := update b code mask cols labels s e
    let z := loop l y.val
    ⟨z.val,y.ops+z.ops,max y.peak z.peak⟩

theorem loop_cost (h : cols.length ≤ Fintype.card I) {L : Base b D}
    (hq : Fintype.card Q ≤ Fintype.card (U × Z))
    (l : List (ImageIndex b)) {s : Table b D} (g : OAFastMap119.Good b L s) :
    let z := loop b code mask cols labels l s
    z.val = solve b code mask cols labels s l ∧
    z.ops ≤ l.length * (labels.length * (quota (Fintype.card I) (Fintype.card (U × Z))+1)) ∧
    z.peak ≤ 2^width (Fintype.card I) (Fintype.card (U × Z)) := by
  induction l generalizing s with
  | nil => simp [loop,solve]
  | cons e l ih =>
    obtain ⟨eq,good⟩ := update_eq b code mask cols labels h g e
    obtain ⟨val,w,p⟩ := ih good
    let a := labels.filter fun d => decide (ok b s e d)
    have u := best_cost (fun d => points b code mask cols (changeAt b s e d)) a _ _
      (fun d hd => points_cost b code mask cols h
        (good_change b L g (of_decide_eq_true (List.mem_filter.mp hd).2)) hq)
    simp only [loop,eq,List.length_cons,add_mul,one_mul]
    refine ⟨val,?_,max_le u.2 p⟩
    rw [add_comm _ (labels.length*_)]
    exact Nat.add_le_add (u.1.trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))) w

end OAIntCoeff119
#print axioms OAIntCoeff119.best_eq
#print axioms OAIntCoeff119.best_cost
#print axioms OAIntCoeff119.update_eq
#print axioms OAIntCoeff119.loop_cost

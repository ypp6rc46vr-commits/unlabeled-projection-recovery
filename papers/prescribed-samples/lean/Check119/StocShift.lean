import Check119.StocInputShift
import Mathlib.Data.List.MinMax
open Finset Function
namespace StocShift119

def risk (q d K r k : ℕ) := r.choose k * d^k * q^(K-k)

theorem step (q d K r k : ℕ) (le : k ≤ K) (de : d ≤ q) :
    d * risk q d K r (k-1) + (q-d) * risk q d K r k ≤ q * risk q d K (r+1) k := by
  cases k with
  | zero =>
    simp only [risk,Nat.zero_sub,Nat.sub_zero,Nat.choose_zero_right,pow_zero,mul_one,one_mul,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  | succ k =>
    have eq : K-k = K-(k+1)+1 := by omega
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le q d)) _).trans ?_
    simp only [risk,Nat.succ_sub_one,Nat.choose_succ_succ,eq]
    rw [pow_succ q,pow_succ d]
    exact le_of_eq (by ring)

variable {m : ℕ} {W Q : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [AddCommGroup Q]
  (x : W → Fin m → Q) (E : Finset Q) (K : ℕ)

def score (r : ℕ) (k : W → ℕ) :=
  ∑ w,risk (Fintype.card Q) E.card K r (k w)

def next (i : Fin m) (a : Q) (k : W → ℕ) (w : W) :=
  if x w i+a ∈ E then k w-1 else k w

theorem average (r : ℕ) (i : Fin m) (k : W → ℕ) (le : ∀ w,k w ≤ K) :
    ∑ a,score E K r (next x E i a k) ≤ Fintype.card Q * score E K (r+1) k := by
  unfold score
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun w _ => ?_
  have eq : (univ.filter fun a => x w i + a ∈ E).card = E.card := by
    apply card_equiv (Equiv.addLeft (x w i))
    intro a
    simp
  have no : (univ.filter fun a => x w i + a ∉ E).card = Fintype.card Q - E.card := by
    have e := filter_card_add_filter_neg_card_eq_card (fun a => x w i+a ∈ E)
      (s := (univ : Finset Q))
    rw [eq,card_univ] at e
    omega
  unfold next
  simp_rw [apply_ite (risk (Fintype.card Q) E.card K r)]
  rw [sum_ite,sum_const,sum_const,eq,no,smul_eq_mul,smul_eq_mul]
  exact step _ _ _ _ _ (le w) (card_le_univ E)

variable (labels : List Q)
def pick (r : ℕ) (i : Fin m) (k : W → ℕ) :=
  (labels.argmin fun a => score E K r (next x E i a k)).getD 0

theorem best (all : ∀ a,a ∈ labels) (r : ℕ) (i : Fin m) (k : W → ℕ) (le : ∀ w,k w ≤ K) :
    score E K r (next x E i (pick x E K labels r i k) k) ≤ score E K (r+1) k := by
  let f := fun a => score E K r (next x E i a k)
  have h (a : Q) : f (pick x E K labels r i k) ≤ f a := by
    change f ((labels.argmin f).getD 0) ≤ f a
    cases e : labels.argmin f with
    | none => have := all a; simp [List.argmin_eq_none.mp e] at this
    | some y => exact List.le_of_mem_argmin (all a) (show y ∈ labels.argmin f from e)
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Q))
  have hi := sum_le_sum (s:=univ) (fun a _ => h a)
  rw [sum_const,card_univ,smul_eq_mul] at hi
  exact hi.trans (average x E K r i k le)

end StocShift119

namespace StocShift119
variable {m : ℕ} {W Q : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [AddCommGroup Q]
  (x : W → Fin m → Q) (E : Finset Q) (K : ℕ) (labels : List Q)

structure Out (Q : Type) (m : ℕ) where
  z : Fin m → Q
  steps : ℕ

def scan : List (Fin m) → (W → ℕ) → Out Q m
  | [],_ => ⟨0,0⟩
  | i :: tail,k =>
    let a := pick x E K labels tail.length i k
    let y := scan tail (next x E i a k)
    ⟨Function.update y.z i a,y.steps+1⟩

theorem scan_ok (all : ∀ a,a ∈ labels) (l : List (Fin m)) (nd : l.Nodup)
    (k : W → ℕ) (le : ∀ w,k w ≤ K) (safe : score E K l.length k < Fintype.card Q^K) :
    let y := scan x E K labels l k
    y.steps = l.length ∧ ∀ w,(l.toFinset.filter fun i => x w i + y.z i ∈ E).card < k w := by
  induction l generalizing k with
  | nil =>
    refine ⟨rfl,?_⟩
    intro w
    have h : risk (Fintype.card Q) E.card K 0 (k w) ≤ score E K 0 k :=
      single_le_sum (f:=fun u => risk (Fintype.card Q) E.card K 0 (k u))
        (fun _ _ => Nat.zero_le _) (mem_univ w)
    have z : k w ≠ 0 := by
      intro e
      rw [e] at h
      have r := h.trans_lt safe
      simp [risk] at r
    simpa using Nat.pos_of_ne_zero z
  | cons i l ih =>
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    let a := pick x E K labels l.length i k
    let k' := next x E i a k
    let y := scan x E K labels l k'
    have h' : score E K l.length k' < Fintype.card Q^K :=
      (best x E K labels all l.length i k le).trans_lt safe
    have le' (w) : k' w ≤ K := by
      dsimp only [k',next]
      split <;> exact le_trans (by omega) (le w)
    obtain ⟨len,ok⟩ := ih nl k' le' h'
    refine ⟨by rw [scan]; exact congrArg Nat.succ len,?_⟩
    intro w
    change ((i::l).toFinset.filter (fun j => x w j + Function.update y.z i a j ∈ E)).card < k w
    have eq : (l.toFinset.filter fun j => x w j + Function.update y.z i a j ∈ E) =
        l.toFinset.filter fun j => x w j + y.z j ∈ E := by
      apply filter_congr
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact ni (List.mem_toFinset.mp hj)
      rw [Function.update_of_ne ne]
    have no : i ∉ l.toFinset.filter (fun j => x w j + y.z j ∈ E) :=
      fun hi => ni (List.mem_toFinset.mp (mem_filter.mp hi).1)
    have step' : (l.toFinset.filter fun j => x w j + y.z j ∈ E).card < k' w := ok w
    rw [List.toFinset_cons,filter_insert,eq,Function.update_self]
    dsimp only [k',next] at step'
    by_cases h : x w i + a ∈ E
    · rw [if_pos h,card_insert_of_notMem no]
      rw [if_pos h] at step'
      omega
    · rw [if_neg h]
      rwa [if_neg h] at step'

def shifts (u : ℕ) := scan x E (u+1) labels (List.finRange m) (fun _ => u+1)

theorem verified (all : ∀ a,a ∈ labels) (u : ℕ)
    (bound : Fintype.card W * m.choose (u+1) * E.card^(u+1) < Fintype.card Q^(u+1)) :
    let y := shifts x E labels u
    y.steps = m ∧ ∀ w,(univ.filter fun i => x w i + y.z i ∈ E).card ≤ u := by
  have h : score E (u+1) (List.finRange m).length (fun _ : W => u+1) <
      Fintype.card Q^(u+1) := by
    simpa [score,risk,mul_assoc] using bound
  have z := scan_ok x E (u+1) labels all _ (List.nodup_finRange m) _
    (fun _ => le_rfl) h
  simpa [shifts, Nat.lt_succ_iff] using z

end StocShift119
#print axioms StocShift119.step
#print axioms StocShift119.average
#print axioms StocShift119.best
#print axioms StocShift119.scan_ok
#print axioms StocShift119.verified

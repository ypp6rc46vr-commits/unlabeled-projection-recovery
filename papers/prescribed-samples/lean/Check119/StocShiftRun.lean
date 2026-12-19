import Check119.StocShift
import Check119.StocInputMain
open Finset Function StocInput119 StocSize119 OAUniform119
namespace StocShift119

variable {m n t : ℕ} {W Q : Type}

def least (f : Q → ℕ) : List Q → Option (Q × ℕ) × ℕ
  | [] => (none,0)
  | a :: l =>
    let y := least f l
    let c := f a
    let v := match y.1 with
      | none => (a,c)
      | some (d,b) => if b < c then (d,b) else (a,c)
    (some v, y.2 + 1)

theorem least_ok (f : Q → ℕ) (l : List Q) :
    (least f l).1 = (l.argmin f).map (fun d => (d,f d)) ∧ (least f l).2 = l.length := by
  induction l with
  | nil => simp [least]
  | cons a l ih =>
    rw [least,List.argmin_cons,List.length_cons]
    dsimp only
    rw [ih.1,ih.2]
    cases l.argmin f <;> simp
    split <;> rfl

variable [Fintype W] [Fintype Q] [DecidableEq Q] [AddCommGroup Q]
    (x : W → Fin m → Q) (E : Finset Q) (K : ℕ) (labels : List Q)

def run : List (Fin m) → (W → ℕ) → Out Q m
  | [],_ => ⟨0,0⟩
  | i :: l,k =>
    let z := least (fun a => score E K l.length (next x E i a k)) labels
    let a := (z.1.map Prod.fst).getD 0
    let y := run l (next x E i a k)
    ⟨Function.update y.z i a,y.steps+z.2⟩

theorem run_ok (l : List (Fin m)) (k : W → ℕ) :
    let y := run x E K labels l k
    y.z = (scan x E K labels l k).z ∧ y.steps = l.length * labels.length := by
  induction l generalizing k with
  | nil => simp [run,scan]
  | cons i l ih =>
    let f := fun a => score E K l.length (next x E i a k)
    have eq : ((least f labels).1.map Prod.fst).getD 0 = pick x E K labels l.length i k := by
      rw [(least_ok _ _).1]
      unfold pick
      change (((labels.argmin f).map (fun d => (d,f d))).map Prod.fst).getD 0 =
        (labels.argmin f).getD 0
      cases labels.argmin f <;> rfl
    dsimp only
    rw [run,scan,List.length_cons,Nat.succ_mul]
    dsimp only
    rw [eq,(least_ok _ _).2,(ih _).1,(ih _).2]
    exact ⟨rfl,rfl⟩

def select (e : Q ≃ Fin (Fintype.card Q)) (u : ℕ) :=
  run x E (u+1) (List.ofFn e.symm) (List.finRange m) (fun _ => u+1)

theorem select_ok (e : Q ≃ Fin (Fintype.card Q)) (u : ℕ)
    (bound : Fintype.card W * m.choose (u+1) * E.card^(u+1) < Fintype.card Q^(u+1)) :
    let y := select x E e u
    y.steps = m*Fintype.card Q ∧ ∀ w,(univ.filter fun i => x w i + y.z i ∈ E).card ≤ u := by
  have cover (a : Q) : a ∈ List.ofFn e.symm :=
    List.mem_ofFn.mpr ⟨e a,e.symm_apply_apply a⟩
  have z := (verified x E _ cover u bound).2
  obtain ⟨eq,c⟩ := run_ok x E (u+1) (List.ofFn e.symm) (List.finRange m) (fun _ => u+1)
  unfold select
  dsimp only
  rw [eq,c,List.length_ofFn,List.length_finRange]
  exact ⟨rfl,z⟩

omit [DecidableEq Q] [AddCommGroup Q] in
theorem score_upper (r : ℕ) (k : W → ℕ) (le : ∀ w,k w ≤ K) :
    score E K r k ≤ Fintype.card W * (2^r * Fintype.card Q^K) := by
  rw [← card_univ,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro w _
  unfold risk
  rw [mul_assoc]
  refine Nat.mul_le_mul (choose_le _ _) ?_
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_univ E) _)).trans ?_
  rw [← pow_add,Nat.add_sub_of_le (le w)]

end StocShift119
#print axioms StocShift119.least_ok
#print axioms StocShift119.run_ok
#print axioms StocShift119.select_ok
#print axioms StocShift119.score_upper

namespace StocShift119
variable {m n t : ℕ} {W Q : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [AddCommGroup Q]
    (x : W → Fin m → Q) (c : Channel Q n) (e : Q ≃ Fin (Fintype.card Q))

def activeSet := univ.filter fun q => c.a q ≠ c.b q

def program (t : ℕ) :=
  if limit m n t = m then (⟨0,0⟩ : Out Q m) else select x (activeSet c) e (limit m n t)

theorem program_ok (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (hq : Fintype.card Q = 2^L m n t) (hw : Fintype.card W = 2^bits m n t)
    (h : ∀ T : Finset (Fin m),T.card = t → UniformOn T x)
    (small : (activeSet c).card ≤ 4*n) :
    let y := program x c e t
    y.steps ≤ m*Fintype.card Q ∧ (∀ T : Finset (Fin m),T.card = t →
      UniformOn T (fun w i => x w i + y.z i)) ∧
      ∀ w, (Active c (fun i => x w i + y.z i)).card ≤ limit m n t := by
  intro y
  have good (z : Fin m → Q) (T : Finset (Fin m)) (hT : T.card = t) :
      UniformOn T (fun w i => x w i + z i) := by
    intro a b
    let f := fun i => Equiv.addRight (z i)
    change count (project T (fun w i => f i (x w i))) a =
      count (project T (fun w i => f i (x w i))) b
    rw [relabel T x f a,relabel T x f b]
    exact h T hT _ _
  refine ⟨?_,good y.z,?_⟩ <;> unfold y program <;> split
  · exact Nat.zero_le _
  · exact (by rw [(run_ok _ _ _ _ _ _).2,List.length_finRange,List.length_ofFn] :
      (run x (activeSet c) (limit m n t+1) (List.ofFn e.symm) (List.finRange m)
        (fun _ => limit m n t+1)).steps ≤ m*Fintype.card Q)
  · rename_i eq
    rw [eq]
    exact fun _ => (card_le_univ _).trans_eq (Fintype.card_fin _)
  · rename_i ne
    have eq : limit m n t = 2*L m n t*t :=
      min_eq_right (le_of_not_ge (fun h => ne (min_eq_left h)))
    have bound : Fintype.card W * m.choose (limit m n t+1) * (activeSet c).card^(limit m n t+1) <
        Fintype.card Q^(limit m n t+1) := by
      rw [hq,hw,eq]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)).trans_lt (numerical ht hm hn)
    intro w
    simpa [Active,activeSet] using (select_ok x (activeSet c) e _ bound).2 w

end StocShift119
#print axioms StocShift119.program_ok
#check StocShift119.program_ok

namespace StocShift119

theorem selected_list (m n t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (c : Channel (ZMod (2 ^ L m n t)) n) (bal : Balanced c)
    (small : (activeSet c).card ≤ 4*n) :
    ∃ Y : Fin (StocSize119.initial m n t) → Fin m → Fin n, Strength t Y := by
  let q := 2 ^ L m n t
  let e := (ZMod.finEquiv q).symm.toEquiv.trans (finCongr (ZMod.card q).symm)
  obtain ⟨x,hx⟩ := binary m t (L m n t)
  have h : Fintype.card (Fin (L m n t*t + StocBlock119.extra m t 2) → ZMod 2) = 2^bits m n t := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,StocBlock119.extra,bits,add_assoc]
  obtain ⟨_,hu,hc⟩ := program_ok x c e ht hm hn (ZMod.card _) h hx small
  obtain ⟨Y,hY⟩ := lift _ hu c bal (by omega) (min_le_left _ _) hc
  apply number Y hY
  rw [Fintype.card_prod,Fintype.card_fin,h]
  rfl

end StocShift119
#print axioms StocShift119.selected_list
#check StocShift119.selected_list

import Check119.OARankDP
open OARankStep119
namespace OARankDP119

/-- Values for a single cell, including the two possible branches. The trace
is for verification only. Neither branch constructs a trace in the solver. -/
def operands (q B C M w x y : ℕ) : List ℕ :=
  [w,w*q,x,y,B-w,w*x,(B-w)*y,w*x+(B-w)*y,C*(w*x+(B-w)*y),M*x]

def trace (q B C M w : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => operands q B C M w x (xs.headD 0) ++ trace q B C M (w*q) xs

def traces (q b B C M : ℕ) (f : ℕ → ℕ) : List Bool → List ℕ
  | [] => tab 0 (b+1) f
  | _ :: rest =>
    trace q B C M 1 (rows q b B C M f rest).vals ++ traces q b B C M f rest

theorem weighted_le {B w x y W : ℕ} (hw : w ≤ B) (hx : x ≤ W) (hy : y ≤ W) :
    w*x+(B-w)*y ≤ B*W := by
  have e := Nat.add_le_add (Nat.mul_le_mul_left w hx) (Nat.mul_le_mul_left (B-w) hy)
  rwa [← add_mul,Nat.add_sub_of_le hw] at e

theorem cell_le {B C w x y W : ℕ} (use : Bool)
    (hw : w ≤ B) (hx : x ≤ W) (hy : y ≤ W) :
    cell B C (B*C) use w x y ≤ (B*C)*W := by
  cases use with
  | false => exact Nat.mul_le_mul_left _ hx
  | true =>
    have h := Nat.mul_le_mul_left C (weighted_le hw hx hy)
    rwa [← mul_assoc,Nat.mul_comm C B] at h

theorem head_bound {xs : List ℕ} {W : ℕ} (l : ∀ v ∈ xs, v ≤ W) : xs.headD 0 ≤ W := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs => exact l x (by simp)

theorem sweep_bound (q b C W : ℕ) (hq : 0 < q) (use : Bool)
    (xs : List ℕ) (l : ∀ v ∈ xs, v ≤ W) (a : ℕ) (le : a+xs.length ≤ b+1) :
    ∀ v ∈ (sweep q (q^b) C (q^b*C) use (q^a) xs).vals, v ≤ q^b*C*W := by
  induction xs generalizing a with
  | nil => simp [sweep]
  | cons x xs ih =>
    rw [List.length_cons] at le
    rw [sweep]
    have hxs : ∀ v ∈ xs, v ≤ W := fun v hv => l v (List.mem_cons_of_mem _ hv)
    simp only [List.mem_cons,← pow_succ]
    rintro _ (rfl|hm)
    · exact cell_le use (Nat.pow_le_pow_right hq (by omega)) (l x (by simp)) (head_bound hxs)
    · exact ih hxs (a+1) (by omega) _ hm

theorem tab_bound (a n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) : ∀ v ∈ tab a n f, v ≤ 1 := by
  induction n generalizing a with
  | zero => simp [tab]
  | succ n ih =>
    simp only [tab,List.mem_cons]
    rintro _ (rfl|hm)
    · exact hf a
    · exact ih (a+1) _ hm

theorem rows_bound (q b C : ℕ) (hq : 0 < q) (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1)
    (flags : List Bool) :
    ∀ v ∈ (rows q b (q^b) C (q^b*C) f flags).vals, v ≤ (q^b*C)^flags.length := by
  induction flags with
  | nil => simpa [rows] using tab_bound 0 (b+1) f hf
  | cons use rest ih =>
    have l := (rows_work q b (q^b) C (q^b*C) f rest).1
    have s := sweep_bound q b C _ hq use _ ih 0 (by rw [l,zero_add])
    simpa only [rows,List.length_cons,pow_succ',pow_zero] using s

theorem dp_bound (q h b : ℕ) (hq : 0 < q) (hb : b ≤ h)
    (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (flags : List Bool) :
    ∀ v ∈ (dp q h b f flags).vals, v ≤ q^(h*flags.length) := by
  have e := rows_bound q b (q^(h-b)) hq f hf flags
  simpa only [dp,power_exact,← pow_add,Nat.add_sub_of_le hb,pow_mul] using e

theorem bits_pow {q k x : ℕ} (h : x ≤ q^k) :
    x.size ≤ k*q.size+1 := by
  have le := Nat.pow_le_pow_left (Nat.lt_size_self q).le k
  rw [← pow_mul,Nat.mul_comm q.size] at le
  exact (Nat.size_le_size (h.trans le)).trans_eq Nat.size_pow

end OARankDP119
#print axioms OARankDP119.cell_le
#print axioms OARankDP119.sweep_bound
#print axioms OARankDP119.rows_bound
#print axioms OARankDP119.dp_bound
#print axioms OARankDP119.bits_pow

namespace OARankDP119

theorem operands_bound {q B C w x y W L : ℕ} (hw : w ≤ B) (hc : 0 < C)
    (hx : x ≤ W) (hy : y ≤ W) (lB : B ≤ L) (lW : W ≤ L)
    (lw : w*q ≤ L) (l : B*C*W ≤ L) :
    ∀ v ∈ operands q B C (B*C) w x y, v ≤ L := by
  have l' := l
  rw [mul_comm B C,mul_assoc] at l'
  have e := weighted_le hw hx hy
  have u := (Nat.le_mul_of_pos_left (B*W) hc).trans l'
  have s := e.trans u
  have p := (Nat.le_add_right _ _).trans s
  have r := (Nat.le_add_left _ _).trans s
  simp only [operands,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨hw.trans lB,lw,hx.trans lW,hy.trans lW,(Nat.sub_le _ _).trans lB,p,r,s,
    (Nat.mul_le_mul_left C e).trans l',(Nat.mul_le_mul_left _ hx).trans l⟩

theorem trace_bound (q b C W L : ℕ) (hq : 0 < q) (hc : 0 < C)
    (lp : q^(b+1) ≤ L) (lw : W ≤ L) (l : q^b*C*W ≤ L)
    (xs : List ℕ) (v : ∀ x ∈ xs, x ≤ W) (a : ℕ) (le : a+xs.length ≤ b+1) :
    ∀ x ∈ trace q (q^b) C (q^b*C) (q^a) xs, x ≤ L := by
  induction xs generalizing a with
  | nil => simp [trace]
  | cons x xs ih =>
    rw [List.length_cons] at le
    have hxs : ∀ y ∈ xs, y ≤ W := fun y hy => v y (List.mem_cons_of_mem _ hy)
    rw [trace]
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact operands_bound (Nat.pow_le_pow_right hq (by omega)) hc (v x (by simp))
        (head_bound hxs) ((Nat.pow_le_pow_right hq (by omega)).trans lp) lw
        (by rw [← pow_succ]; exact (Nat.pow_le_pow_right hq (by omega)).trans lp) l z hz
    · rw [← pow_succ] at hz
      exact ih hxs (a+1) (by omega) z hz

theorem traces_bound (q b C L : ℕ) (hq : 0 < q) (hc : 0 < C) (lp : q^(b+1) ≤ L)
    (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (flags : List Bool) (l : (q^b*C)^flags.length ≤ L) :
    ∀ v ∈ traces q b (q^b) C (q^b*C) f flags, v ≤ L := by
  induction flags with
  | nil =>
    rw [List.length_nil,pow_zero] at l
    exact fun v hv => (tab_bound 0 (b+1) f hf v hv).trans l
  | cons use rest ih =>
    rw [List.length_cons,pow_succ'] at l
    have lr := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos hq) hc)).trans l
    have e := rows_bound q b C hq f hf rest
    have len := (rows_work q b (q^b) C (q^b*C) f rest).1
    have t := trace_bound q b C _ L hq hc lp lr l _ e 0 (by rw [len,zero_add])
    rw [pow_zero] at t
    rw [traces]
    exact fun v hv => (List.mem_append.mp hv).elim (t v) (ih lr v)

/-- Covers power precomputation (including each lower power), the updated
rank weight and every score intermediate of every pass. -/
theorem dp_bits (q h b : ℕ) (hq : 0 < q) (hb : b ≤ h)
    (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (flags : List Bool) :
    let bits := (h*flags.length + h+1)*q.size + 1
    (∀ i ≤ h, (power q i).1.size ≤ bits) ∧
    (∀ v ∈ traces q b (q^b) (q^(h-b)) (q^h) f flags, v.size ≤ bits) ∧
    (∀ v ∈ (dp q h b f flags).vals, v.size ≤ (h*flags.length)*q.size + 1) := by
  intro bits
  have l : (q^b*q^(h-b))^flags.length ≤ q^(h*flags.length + h+1) := by
    rw [← pow_add,Nat.add_sub_of_le hb,← pow_mul]
    exact Nat.pow_le_pow_right hq (by omega)
  have t := traces_bound q b _ _ hq (Nat.pow_pos hq)
    (Nat.pow_le_pow_right hq (by omega)) f hf flags l
  rw [← pow_add,Nat.add_sub_of_le hb] at t
  refine ⟨?_,fun v hv => bits_pow (t v hv),fun v hv => bits_pow (dp_bound q h b hq hb f hf flags v hv)⟩
  intro i hi
  rw [power_exact]
  exact bits_pow (Nat.pow_le_pow_right hq (show i ≤ h*flags.length+h+1 by omega))

end OARankDP119
#print axioms OARankDP119.operands_bound
#print axioms OARankDP119.trace_bound
#print axioms OARankDP119.traces_bound
#print axioms OARankDP119.dp_bits

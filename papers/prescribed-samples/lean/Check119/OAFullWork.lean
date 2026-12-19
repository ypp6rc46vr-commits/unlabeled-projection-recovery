import Check119.OAExecutable
import Check119.OARankDPField
import Check119.OARankDPCost

namespace OAExecutable119
open OARankStep119 OADistance119 OAEnumerate119 OARankDP119 OARankElim119 Finset

/-- A bound for one matrix, in terms of the final output length. -/
def oneMatrix (w : ℕ) :=
  w * (w^6*(w+1+(w+1)*(w*6)) + (w^2+1)*w^6 + w^2)
    + w * ((w^2+2) * (w^6*(w * budget w)))

section General
variable {H T Q : Type} {E : T → Type} [Field Q] [DecidableEq Q] [Fintype Q]
  [Fintype H] [∀ j, Fintype (E j)] [∀ j, LinearOrder (E j)]
  (α : ∀ j, E j ↪ H) (target : T → ℕ) (ts : List T) (xs : List (H → Q))
  {n : ℕ} (tests : T → Fin n → Bool)

def matrixOps :=
  arithmetic (Fintype.card Q) (Fintype.card H) (xs.length+1)
    (fun j => Fintype.card (E j)) target ts n tests +
  fieldWork α target ts 0 xs n tests (fun _ => []) (fun _ => 0)

theorem matrixOps_le (w : ℕ) (hc : n ≤ w) (hh : Fintype.card H ≤ w)
    (hl : ts.length ≤ w^6) (hv : xs.length ≤ w^2) :
    matrixOps α target ts xs tests ≤ oneMatrix w := by
  have hb (j : T) := Fintype.card_le_of_injective _ (α j).injective
  refine Nat.add_le_add
    ((arithmetic_bound _ _ _ _ _ hb _ _ _).trans (Nat.mul_le_mul hc ?_))
    ((matrix_field_bound _ _ _ _ _ _ _).trans (Nat.mul_le_mul hc ?_))
  · refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hl ?_)
      (Nat.mul_le_mul (Nat.add_le_add_right hv _) hl)) (by simpa using hv)
    exact Nat.add_le_add (Nat.add_le_add_right hh _)
      (Nat.mul_le_mul (Nat.add_le_add_right hh _) (Nat.mul_le_mul_right _ hc))
  · exact Nat.mul_le_mul (Nat.add_le_add_right hv _)
      (Nat.mul_le_mul hl (Nat.mul_le_mul hc (budget_mono hh)))
end General

variable {P Q : Type} [Fintype P] [DecidableEq P]
  (K : P → Type) [∀ p,Field (K p)] [∀ p,Fintype (K p)] [∀ p,DecidableEq (K p)]
  [Field Q] [Fintype Q] [DecidableEq Q]
  (eq : Q ≃ Fin (Fintype.card Q)) (ek : ∀ p, K p ≃ Fin (Fintype.card (K p)))
  (ed : (∀ p,K p) ≃ Fin (Fintype.card (∀ p,K p)))
  (hd : Fintype.card (∀ p,K p) ∣ Fintype.card Q - 1)

def outerOps (m t : ℕ) :=
  matrixOps (outerRows (m:=m) (t:=t)) outerGoal (tests m t (8*t)) (vectors eq (4*t))
    computableOuterCols

def seedOps (t : ℕ) :=
  matrixOps (fun _ : Seed t => Function.Embedding.refl (Fin (18*t))) seedGoal
    (tests (128*t) t (112*t)) (vectors eq (18*t)) computableSeedCols

omit [∀ p,DecidableEq (K p)] in
theorem factor_size (p : P) : Fintype.card (K p) ≤ Fintype.card (∀ i,K i) := by
  apply Fintype.card_le_of_surjective (fun f : ∀ i,K i => f p)
  exact fun a => ⟨Function.update (fun i => (0 : K i)) p a,Function.update_self _ _ _⟩

omit [∀ p,DecidableEq (K p)] in
theorem factor_count : Fintype.card P ≤ Fintype.card (∀ i,K i) := by
  refine Fintype.card_le_of_injective (fun p i => if p = i then (1 : K i) else 0) ?_
  intro p j h
  by_contra ne
  have := congrFun h j
  simp [ne] at this

def budgetAll (w : ℕ) := (1+w)*oneMatrix w + OAIntCoeff119.work w

theorem combined (m t : ℕ) (ht : 1 ≤ t) (hm : 256*t ≤ m)
    (hq : 16*m^2 < Fintype.card Q*t^2)
    (hn : 2 ≤ Fintype.card (∀ p,K p))
    (cut : (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)^32 <
      (Fintype.card (∀ p,K p))^(7*m)) :
    let z := construct K eq ek ed hd m t ht hm hq
    let s := rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t
    ArraySpec t s z.val ∧
    outerOps eq m t + (∑ p, seedOps (ek p) t) + z.ops ≤ budgetAll (m*s) ∧
    z.peak.size ≤ OAIntCoeff119.bits (m*s) := by
  intro z s
  obtain ⟨spec,op,pk⟩ := main K eq ek ed hd m t ht hm hq hn cut
  have qpos : 0 < Fintype.card Q := Fintype.card_pos
  have ns : Fintype.card (∀ p,K p) ≤ s := (OACost119.lower t _ _ ht hn qpos).1
  have sp : 0 < s := lt_of_lt_of_le (by omega) ns
  have sw : s ≤ m*s := Nat.le_mul_of_pos_left _ (by omega)
  have mw : m ≤ m*s := Nat.le_mul_of_pos_right _ sp
  have pow2 := Nat.pow_le_pow_left sw 2
  have pow6 := Nat.pow_le_pow_left sw 6
  obtain ⟨a,b,_⟩ := OACost119.main_counts m t _ _ _ ht (by omega) hn hq hn le_rfl
  have first : outerOps eq m t ≤ oneMatrix (m*s) := by
    apply matrixOps_le _ _ _ _ _ _ mw
    · rw [Fintype.card_fin]; omega
    · rw [tests_length]
      exact b.le.trans ((Nat.pow_le_pow_right sp (by decide : 2 ≤ 6)).trans pow6)
    rw [vectors_len]
    exact a.trans pow2
  have other (p : P) : seedOps (ek p) t ≤ oneMatrix (m*s) := by
    obtain ⟨_,_,c,d,_⟩ := OACost119.main_counts m t _ _ _ ht (by omega) hn hq
      Fintype.one_lt_card (factor_size K p)
    apply matrixOps_le
    · omega
    · rw [Fintype.card_fin]; omega
    · rw [tests_length]
      exact d.le.trans pow6
    rw [vectors_len]
    exact c.trans (by simpa only [pow_one] using
      (Nat.pow_le_pow_right sp (by decide : 1 ≤ 2)).trans pow2)
  have all : (∑ p, seedOps (ek p) t) ≤ m*s * oneMatrix (m*s) := by
    refine (sum_le_sum (fun i _ => other i)).trans ?_
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((factor_count K).trans (ns.trans sw))
  refine ⟨spec,Nat.add_le_add ?_ op,pk⟩
  rw [add_mul,one_mul]
  exact Nat.add_le_add first all
end OAExecutable119
#print axioms OAExecutable119.matrixOps_le
#print axioms OAExecutable119.factor_size
#print axioms OAExecutable119.factor_count
#print axioms OAExecutable119.combined

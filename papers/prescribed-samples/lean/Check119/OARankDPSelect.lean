import Check119.OARankDPBits
open OARankStep119
namespace OARankDP119

structure Choice (X : Type) where
  item : X
  score : ℕ
  comparisons : ℕ
  deriving Repr

variable {X T : Type}

/-- A strict improvement by the suffix is necessary to discard the head. -/
def firstMin (cost : X → ℕ) (x : X) : List X → Choice X
  | [] => ⟨x,cost x,0⟩
  | y :: ys =>
    let best := firstMin cost y ys
    let v := cost x
    if v ≤ best.score then ⟨x,v,best.comparisons + 1⟩
    else ⟨best.item,best.score,best.comparisons + 1⟩

theorem firstMin_exact (cost : X → ℕ) (x : X) (xs : List X) :
    let r := firstMin cost x xs
    r.score = cost r.item ∧ r.comparisons = xs.length ∧
    (∀ y ∈ x :: xs, r.score ≤ cost y) ∧
    ∃ l u : List X, x :: xs = l ++ r.item :: u ∧ ∀ y ∈ l, r.score < cost y := by
  induction xs generalizing x with
  | nil => exact ⟨rfl,rfl,by simp [firstMin],[],[],rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨eq,n,h,l,u,e,earlier⟩ := ih y
    rw [firstMin]
    dsimp only
    split
    · rename_i le
      refine ⟨rfl,by simp [n],?_,[],y::ys,rfl,by simp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact le_rfl
      · exact le.trans (h _ hz)
    · rename_i neg
      refine ⟨eq,by simp [n],?_,x::l,u,congrArg (List.cons x) e,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact (lt_of_not_ge neg).le
        · exact h _ hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact lt_of_not_ge neg
        · exact earlier _ hz

def tables (q h : ℕ) (b target : T → ℕ) (remaining : T → List Bool)
    (tests : List T) : List (T × Row) :=
  tests.map fun j => (j,dp q h (b j) (miss (target j)) (remaining j))

def score (cached : List (T × Row)) (ranks : T → ℕ) : ℕ :=
  (cached.map fun p => p.2.vals.getD (ranks p.1) 0).sum

theorem score_exact (q h : ℕ) (b target : T → ℕ) (n : ℕ)
    (tests : List T) (remaining : T → Fin n → Bool) (ranks : T → ℕ)
    (hb : ∀ j, b j ≤ h) (hr : ∀ j, ranks j ≤ b j) :
    score (tables q h b target (fun j => List.ofFn (remaining j)) tests) ranks =
      (tests.map fun j => future q h (b j) (miss (target j)) n (remaining j) (ranks j)).sum := by
  induction tests with
  | nil => rfl
  | cons j js ih =>
    change eval q h (b j) (miss (target j)) (List.ofFn (remaining j)) (ranks j) +
      score (tables q h b target (fun j => List.ofFn (remaining j)) js) ranks = _
    rw [eval_exact q h _ (hb j) _ _ _ _ (hr j),ih,List.map_cons,List.sum_cons]

theorem score_bound (q h : ℕ) (hq : 0 < q) (b target : T → ℕ) (n : ℕ)
    (tests : List T) (remaining : T → Fin n → Bool) (ranks : T → ℕ)
    (hb : ∀ j, b j ≤ h) (hr : ∀ j, ranks j ≤ b j) :
    score (tables q h b target (fun j => List.ofFn (remaining j)) tests) ranks ≤
      tests.length * q^(h*n) := by
  induction tests with
  | nil => simp [tables,score]
  | cons j js ih =>
    let flags := List.ofFn (remaining j)
    let row := dp q h (b j) (miss (target j)) flags
    have l : ranks j < row.vals.length := by
      rw [(dp_work _ _ _ (hb j) _ _).1]
      exact Nat.lt_succ_of_le (hr j)
    have hf : ∀ k, miss (target j) k ≤ 1 := by intro k; unfold miss; split <;> omega
    have v := dp_bound q h (b j) hq (hb j) _ hf flags _ (List.getElem_mem l)
    rw [show flags.length = n by simp [flags]] at v
    simp only [tables,score,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    rw [Nat.add_comm _ (q^(h*n))]
    apply Nat.add_le_add _ ih
    change row.vals.getD (ranks j) 0 ≤ _
    simpa [List.getD,List.getElem?_eq_getElem l] using v


end OARankDP119
#print axioms OARankDP119.firstMin_exact
#print axioms OARankDP119.score_exact
#print axioms OARankDP119.score_bound

namespace OARankDP119
open Finset Module
variable {H Q T : Type} {E : T → Type} [Field Q] [Fintype Q] [Fintype T]
  [Fintype H] [∀ j, Fintype (E j)]
  (α : ∀ j, E j ↪ H) (target : T → ℕ) (S : ∀ j, Space (E j) Q)

def Complete (ts : List T) := ts.Nodup ∧ ∀ j, j ∈ ts

include α in
theorem score_potential (n : ℕ) (tests : T → Fin n → Bool) (ts : List T)
    (hts : Complete ts) (r : T → ℕ) (hr : ∀ j, r j = finrank Q (S j)) :
    score (tables (Fintype.card Q) (Fintype.card H) (fun j => Fintype.card (E j))
      target (fun j => List.ofFn (tests j)) ts) r = potential (H := H) target S tests := by
  classical
  have hb := fun j => Fintype.card_le_of_injective _ (α j).injective
  have rb (j) : r j ≤ Fintype.card (E j) := by
    rw [hr,← finrank_pi Q]
    exact (S j).finrank_le
  have allT : ts.toFinset = univ := by ext j; simp [hts.2 j]
  rw [score_exact _ _ _ _ _ _ _ _ hb rb,← List.sum_toFinset _ hts.1,allT]
  simp only [potential,hr]

end OARankDP119
#print axioms OARankDP119.score_potential

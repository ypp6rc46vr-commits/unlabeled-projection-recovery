import Check119.OARankElim
namespace OARankElim119
open OARankStep119 Module Finset
variable {E Q : Type} [Field Q] [LinearOrder E]

theorem tab_count (v : E → Q) (c : ℕ) (is : List E) : (tab v c is).2 = is.length * c := by
  induction is with
  | nil => simp [tab]
  | cons i is ih => simp [tab,ih,Nat.succ_mul]

variable [Fintype E]
theorem cache_count (v : E → Q) (c : ℕ) : (cache v c).2 = Fintype.card E * c := by
  rw [cache,tab_count,length_sort,card_univ]

variable [DecidableEq Q] {s : State E Q} {S : Space E Q}

theorem run_count (s : State E Q) (v : E → Q) :
    (run s v).2 = rank s * (Fintype.card E * 2) +
      if rank (insert s v) = rank s then 0 else Fintype.card E + 1 := by
  unfold insert rank
  induction s generalizing v with
  | nil =>
    rw [run]
    dsimp only
    split <;> simp [cache_count]
  | cons p s ih =>
    obtain ⟨i,u⟩ := p
    rw [run]
    simp only [List.length_cons,Nat.add_right_cancel_iff,cache_count,ih,Nat.succ_mul]
    omega

theorem Rep.count (h : Rep s S) (v : E → Q) [Decidable (v ∈ S)] :
    (run s v).2 = finrank Q S * (Fintype.card E * 2) +
      if v ∈ S then 0 else Fintype.card E + 1 := by
  rw [run_count,h.rank,(h.insert v).rank,step_rank]
  by_cases hv : v ∈ S <;> simp [hv]

def budget (n : ℕ) := n * (n*2) + (n+1)

theorem Rep.bound (h : Rep s S) (v : E → Q) : (run s v).2 ≤ budget (Fintype.card E) := by
  rw [run_count,h.rank,budget]
  have hf := S.finrank_le
  rw [Module.finrank_pi] at hf
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hf) (by split <;> omega)

/-- Sequentially insert columns, retaining the cached pivot list. -/
def feed (s : State E Q) : List (E → Q) → State E Q × ℕ
  | [] => (s,0)
  | v :: vs =>
    let z := run s v
    let y := feed z.1 vs
    (y.1,z.2 + y.2)

theorem Rep.feed_spec (h : Rep s S) (cols : List (E → Q)) :
    Rep (feed s cols).1 (S ⊔ Submodule.span Q {x | x ∈ cols}) ∧
      (feed s cols).2 ≤ cols.length * budget (Fintype.card E) := by
  induction cols generalizing s S with
  | nil =>
    simpa [feed] using h
  | cons v vs ih =>
    obtain ⟨hr,hc⟩ := ih (h.insert v)
    have eq : {x | x ∈ v :: vs} = Insert.insert v {x | x ∈ vs} := by ext; simp
    rw [eq,Submodule.span_insert,← sup_assoc,feed]
    refine ⟨hr,?_⟩
    rw [List.length_cons,Nat.succ_mul,add_comm (vs.length * _)]
    exact Nat.add_le_add (h.bound v) hc

variable {J : Type} [Fintype J] [LinearOrder J]

def matrixEval (A : Matrix E J Q) : ℕ × ℕ :=
  let z := feed nil ((univ.sort (· ≤ ·)).map A.col)
  (rank z.1,z.2)

theorem matrix_spec (A : Matrix E J Q) :
    (matrixEval A).1 = A.rank ∧
    (matrixEval A).2 ≤ Fintype.card J * budget (Fintype.card E) := by
  let cols := (univ.sort (· ≤ ·)).map A.col
  have eq : {x | x ∈ cols} = Set.range A.col := by ext; simp [cols,Set.mem_range]
  have e : cols.length = Fintype.card J := by simp [cols]
  have h : Rep (nil : State E Q) ⊥ := Rep.nil
  obtain ⟨hr,hc⟩ := h.feed_spec cols
  rw [eq,bot_sup_eq] at hr
  rw [e] at hc
  exact ⟨hr.rank.trans A.rank_eq_finrank_span_cols.symm,hc⟩
end OARankElim119
#print axioms OARankElim119.run_count
#print axioms OARankElim119.Rep.count
#print axioms OARankElim119.Rep.bound
#print axioms OARankElim119.Rep.feed_spec
#print axioms OARankElim119.matrix_spec

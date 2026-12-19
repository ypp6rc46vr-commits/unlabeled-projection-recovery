import Check119.OARankStep

namespace OARankElim119
open Module OARankStep119 Finset Function
variable {E Q : Type} [Field Q]

abbrev State (E Q : Type) := List (E × (E → Q))

def nil : State E Q := []

def rank (s : State E Q) := s.length

/-- Each pivot is 1 in its column and vanishes on all subsequent columns. -/
inductive Rep : State E Q → Space E Q → Prop
  | nil : Rep [] ⊥
  | cons {s : State E Q} {S : Space E Q} {i : E} {u : E → Q}
    (tail : Rep s S) (pivot : u i = 1) (zeros : ∀ w ∈ S,w i = 0) :
    Rep ((i,u) :: s) (step S u)

variable {s : State E Q} {S : Space E Q}

theorem Rep.rank [Fintype E] (h : Rep s S) : OARankElim119.rank s = finrank Q S := by
  induction h with
  | nil => simp [OARankElim119.rank]
  | @cons s S i u _ pivot zeros ih =>
    have ne : u ∉ S := fun hu => zero_ne_one ((zeros _ hu).symm.trans pivot)
    rw [step_rank,if_neg ne,← ih]
    rfl

theorem step_le (S T : Space E Q) (v : E → Q) : step S v ≤ T ↔ S ≤ T ∧ v ∈ T := by
  rw [step,sup_le_iff,Submodule.span_singleton_le_iff_mem]

theorem step_member (S : Space E Q) (v : E → Q) : v ∈ step S v :=
  (step_le S _ v).mp le_rfl |>.2

theorem step_base (S : Space E Q) (v : E → Q) : S ≤ step S v := le_sup_left

theorem clear_span (S : Space E Q) (u v : E → Q) (c : Q) :
    step (step S (v - c • u)) u = step (step S u) v := by
  apply le_antisymm
  · rw [step_le,step_le]
    have hu := step_base (step S u) v (step_member S u)
    exact ⟨⟨(step_base S u).trans (step_base _ _),
      (step (step S u) v).sub_mem (step_member _ _) ((step (step S u) v).smul_mem _ hu)⟩,hu⟩
  · rw [step_le,step_le]
    let W := step (step S (v - c • u)) u
    have hu : u ∈ W := step_member _ _
    have hv : v - c • u ∈ W := step_base _ u (step_member _ _)
    exact ⟨⟨(step_base _ _).trans (step_base _ _),hu⟩,
      by simpa only [sub_add_cancel] using W.add_mem hv (W.smul_mem c hu)⟩

theorem scale_span (S : Space E Q) (v : E → Q) (c : Q) (hc : c ≠ 0) :
    step S (c • v) = step S v := by
  apply le_antisymm
  · rw [step_le]
    exact ⟨step_base _ _,(step S v).smul_mem _ (step_member _ _)⟩
  · rw [step_le]
    exact ⟨step_base _ _,by simpa only [inv_smul_smul₀ hc] using
      (step S (c • v)).smul_mem c⁻¹ (step_member _ _)⟩

theorem clear_zeros {u v : E → Q} {i : E} (pivot : u i = 1) (zeros : ∀ w ∈ S,w i = 0) :
    ∀ w ∈ step S (v - v i • u), w i = 0 := by
  intro w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [zeros x hx,pivot]

section Algorithm
variable [Fintype E] [LinearOrder E] [DecidableEq Q]

/-- Materialize each entry once. Cost c is charged for each field expression. -/
def tab (f : E → Q) (c : ℕ) : List E → (E → Q) × ℕ
  | [] => (0,0)
  | i :: is =>
    let z := tab f c is
    (update z.1 i (f i),z.2 + c)

omit [Fintype E] [DecidableEq Q] in
theorem tab_read (f : E → Q) (c : ℕ) (is : List E) (i : E) (hi : i ∈ is) :
    (tab f c is).1 i = f i := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rw [tab]
    by_cases h : i = j
    · subst i; simp
    · simp only [update_of_ne h]
      exact ih ((List.mem_cons.mp hi).resolve_left h)

def cache (f : E → Q) (c : ℕ) := tab f c (univ.sort (· ≤ ·))

omit [DecidableEq Q] in
theorem cache_value (f : E → Q) (c : ℕ) : (cache f c).1 = f :=
  funext fun i => tab_read _ _ _ _ (by simp)

/-- One insertion, paired with its field-operation count. Every old pivot costs
two operations per entry. A new pivot costs one inverse and one product per entry. -/
def run : State E Q → (E → Q) → State E Q × ℕ
  | [],v =>
    let nz := univ.filter fun i => v i ≠ 0
    if h : nz.Nonempty then
      let i := nz.min' h
      let a := (v i)⁻¹
      let u := cache (a • v) 1
      ([(i,u.1)],u.2+1)
    else ([],0)
  | (i,u) :: tail,v =>
    let c := v i
    let w := cache (v - c • u) 2
    let z := run tail w.1
    ((i,u) :: z.1,w.2 + z.2)

def insert (s : State E Q) (v : E → Q) := (run s v).1

theorem Rep.insert (h : Rep s S) (v : E → Q) :
    Rep (OARankElim119.insert s v) (step S v) := by
  induction h generalizing v with
  | nil =>
    rw [OARankElim119.insert,run]
    dsimp only
    split
    next hh =>
      let i := (univ.filter (fun j => v j ≠ 0)).min' hh
      have hn : v i ≠ 0 := (mem_filter.mp (min'_mem _ hh)).2
      simp only [cache_value]
      rw [← scale_span ⊥ v (v i)⁻¹ (inv_ne_zero hn)]
      exact Rep.cons Rep.nil (by simp [hn,i]) (by simp)
    next hh =>
      have hz : v = 0 := funext fun i => by
        by_contra hv
        exact hh ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
      have hbot : step ⊥ v = (⊥ : Space E Q) := by simp [step,hz]
      rw [hbot]
      exact Rep.nil
  | @cons s S i u _ pivot zeros ih =>
    rw [OARankElim119.insert,run,← clear_span _ _ _ (v i)]
    simp only [cache_value]
    exact Rep.cons (ih _) pivot (clear_zeros pivot zeros)
end Algorithm

end OARankElim119
#print axioms OARankElim119.Rep.nil
#print axioms OARankElim119.clear_span
#print axioms OARankElim119.Rep.insert
#print axioms OARankElim119.Rep.rank

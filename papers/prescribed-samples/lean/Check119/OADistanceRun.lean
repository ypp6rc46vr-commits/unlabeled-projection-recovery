import Check119.OADistanceMain
open Finset
namespace OADistance119
variable {Ω E D : Type} [DecidableEq D] [Fintype D]
variable (obs : E → Ω → D) (w : Ω → ℕ) (labels : List D)

instance minimumDec (e : E) (s : Finset Ω) (d : D) :
    Decidable (Minimum obs w e s d) := by unfold Minimum; infer_instance

def selectLabel (e : E) (s : Finset Ω) : Option D :=
  labels.find? (fun d => decide (Minimum obs w e s d))

def run : List E → Finset Ω → Finset Ω
  | [], s => s
  | e :: l, s =>
    match selectLabel obs w labels e s with
    | none => ∅
    | some d => run l (part obs e s d)

theorem run_greedy (hl : ∀ d, d ∈ labels) (l : List E) (s : Finset Ω) (hs : s.Nonempty) :
    Greedy obs w l s (run obs w labels l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    rw [run]
    cases hd : selectLabel obs w labels e s with
    | none =>
      obtain ⟨d,hd'⟩ := minimum_exists obs w e s hs
      exact (List.find?_eq_none.mp hd d (hl d) (decide_eq_true hd')).elim
    | some d =>
      have h : Minimum obs w e s d := of_decide_eq_true (List.find?_some (p := fun d => decide (Minimum obs w e s d)) hd)
      exact ⟨d,h,ih _ h.1⟩

section Construction

variable {I U Z Q R : Type} [Fintype I] [DecidableEq I]
  [DecidableEq Q] [Fintype Q] [AddCommGroup D]
  (code : U → I → Q) (b : I → Q) (mask : Z → I → D) (F : Z → R → D)
  (slot : U → I → R) {M : I → Type} (label : ∀ i,M i → Q → D)
  [Fintype U] [DecidableEq U] [Fintype Z] [∀ i,Fintype (M i)] [∀ i,Nonempty (M i)]

/-- Reference implementation by exhaustive finite averages. No efficiency claim. -/
def survivors (l : List (ImageIndex b)) :=
  run (observe b label) (cost code b mask label) labels l univ

theorem survivors_far {t : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (bound : CollisionBound b label)
    (cut : (Fintype.card (U × Z))^32 < (Fintype.card D)^(7*Fintype.card I))
    (hl : ∀ d, d ∈ labels) (l : List (ImageIndex b)) (all : ∀ e, e ∈ l) :
    (survivors labels code b mask label l).Nonempty ∧
    ∀ φ ∈ survivors labels code b mask label l, Far (output code b mask F slot label φ) :=
  greedy_selection code b mask F slot label ht hm hc hz hq hn bound cut l all _
    (run_greedy _ _ labels hl l univ univ_nonempty)

end Construction
end OADistance119
#print axioms OADistance119.run_greedy
#print axioms OADistance119.survivors_far

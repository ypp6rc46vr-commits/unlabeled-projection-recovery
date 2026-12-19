import Check119.OADistanceRows
import Check119.OASlots

open Finset OAUniform119 OASlots119
namespace OADistance119
variable {I U Z Q D R : Type} [Fintype I] [DecidableEq I]
  [DecidableEq Q] [DecidableEq D] [AddCommGroup D]
  (code : U → I → Q) (b : I → Q) (mask : Z → I → D) (F : Z → R → D)
  (slot : U → I → R) {M : I → Type} (label : ∀ i,M i → Q → D)
  [Fintype U] [DecidableEq U] [Fintype Z]

abbrev ImageIndex := {p : I × Q // p.2 ≠ b p.1}

def observe (e : ImageIndex b) (φ : ∀ i,M i) : D :=
  label e.val.1 (φ e.val.1) e.val.2

theorem determines (φ ψ : ∀ i,M i)
    (h : ∀ e, observe b label e φ = observe b label e ψ) :
    cost code b mask label φ = cost code b mask label ψ := by
  apply sum_congr rfl
  intro p _
  unfold score witnesses
  apply sum_congr rfl
  intro W _
  apply prod_congr rfl
  intro i hi
  obtain ⟨a,c,_⟩ := (mem_filter.mp (mem_sdiff.mp hi).1).2
  have e (q : Q) (hq : q ≠ b i) : label i (φ i) q = label i (ψ i) q := h ⟨(i,q),hq⟩
  simp only [eqAt,e _ a,e _ c]

variable [∀ i,Fintype (M i)] [∀ i,Nonempty (M i)] [Fintype Q] [Fintype D]

theorem greedy_selection {t : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (bound : CollisionBound b label)
    (cut : (Fintype.card (U × Z))^32 < (Fintype.card D)^(7*Fintype.card I))
    (l : List (ImageIndex b)) (hl : ∀ e, e ∈ l) (s : Finset (∀ i,M i))
    (run : Greedy (observe b label) (cost code b mask label) l univ s) :
    s.Nonempty ∧ ∀ φ ∈ s, Far (output code b mask F slot label φ) := by
  have hlt := expected_lt_one code b mask label hm hc hq hn bound cut
  rw [← card_univ] at hlt
  obtain ⟨ne,zero⟩ := Greedy.zero _ _ run hlt
    (fun φ ψ h => determines code b mask label φ ψ (fun e => h e (hl e)))
  exact ⟨ne,fun φ a => far_of_zero code b mask F slot label ht hm hc hz φ (zero φ a)⟩

theorem exists_balanced_far {t : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (hd : Fintype.card D ∣ Fintype.card Q - 1)
    (cut : (Fintype.card (U × Z))^32 < (Fintype.card D)^(7*Fintype.card I)) :
    ∃ φ : I → Q → D, Balanced b φ ∧
      Far (fun p : U × Z => row code b mask F slot φ p.1 p.2) := by
  obtain ⟨L,bal,bd⟩ := exists_balanced b hd
  let l := (univ : Finset (ImageIndex b)).toList
  obtain ⟨s,run⟩ := greedy_exists (observe b L) (cost code b mask L) l univ univ_nonempty
  obtain ⟨⟨φ,hφ⟩,far⟩ := greedy_selection code b mask F slot L ht hm hc hz hq hn bd cut
      l (by simp [l]) s run
  exact ⟨_,bal φ,far φ hφ⟩

end OADistance119
#print axioms OADistance119.greedy_selection
#print axioms OADistance119.exists_balanced_far

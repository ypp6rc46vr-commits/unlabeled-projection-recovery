import Check119.OAFastMapGreedy
import Check119.OAFastSlotLabel

open OAFastSlot119 OASlots119 OADistance119 OAUniform119 Finset
namespace OAFastMap119
variable {I Q D U Z R : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D] [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (b : I → Q) (code : U → I → Q) (mask : Z → I → D)
  (iE : I ≃ Fin (Fintype.card I)) (qE : Q ≃ Fin (Fintype.card Q))
  (dE : D ≃ Fin (Fintype.card D)) (hd : Fintype.card D ∣ Fintype.card Q - 1)

/-- Entire map selection. No permutations, completions or K-subsets are enumerated. -/
def make : I → Q → D :=
  assign b code mask iE qE dE (fun i => labels qE dE hd (b i))

theorem assign_greedy (L : Base b D) :
    ∃ s : Finset (∀ i, Slot (b i)), s.Nonempty ∧
      Greedy (observe b (lab b L)) (cost code b mask (lab b L))
        (schedule b iE qE) univ s ∧
      ∀ π ∈ s, assign b code mask iE qE dE L = fun i => lab b L i (π i) := by
  have h := solve_spec b L code mask (scan iE) (scan dE) (scan_nodup _) (mem_scan _)
    (mem_scan _) (beginTable b L) (schedule b iE qE) (good_begin b L) (schedule_nodup _ _ _)
    (by intro e _; simp [fresh,beginTable])
  obtain ⟨g,empty,run⟩ := h
  rw [univ_begin] at run
  refine ⟨_,Fintype.piFinset_nonempty.mpr (fun i => (g i).1),run,fun π hp => ?_⟩
  exact read_eq b L (fun e he => ((empty e).mp he).1 (mem_schedule _ _ _ _)) hp

include hd in
theorem make_balanced : Balanced b (make b code mask iE qE dE hd) := by
  obtain ⟨_,⟨π,hπ⟩,_,eq⟩ := assign_greedy b code mask iE qE dE (fun i => labels qE dE hd (b i))
  rw [make,eq π hπ]
  exact (labels_spec qE dE hd b).1 π

variable (F : Z → R → D) (slot : U → I → R)

theorem make_far {t : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (cut : (Fintype.card (U × Z))^32 < (Fintype.card D)^(7*Fintype.card I)) :
    Far (fun p : U × Z => row code b mask F slot (make b code mask iE qE dE hd) p.1 p.2) := by
  let L : Base b D := fun i => labels qE dE hd (b i)
  obtain ⟨s,⟨π,hπ⟩,run,eq⟩ := assign_greedy b code mask iE qE dE L
  rw [make,eq π hπ]
  exact (greedy_selection code b mask F slot (lab b L) ht hm hc hz hq hn
    (labels_spec qE dE hd b).2 cut (schedule b iE qE) (mem_schedule b iE qE) s run).2 π hπ

end OAFastMap119
#print axioms OAFastMap119.assign_greedy
#print axioms OAFastMap119.make_balanced
#print axioms OAFastMap119.make_far

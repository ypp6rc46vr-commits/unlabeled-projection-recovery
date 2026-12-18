import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


def mass (T : (J → α) → ℤ) : ℕ := ∑ x,(T x).natAbs

def vals (T : (J → α) → ℤ) (i : J) : Finset α :=
  (univ.filter (fun x => T x ≠ 0)).image (fun x => x i)

def box (o a x : J → α) : ℤ :=
  ∏ j, ((if x j=o j then 1 else 0)-(if x j=a j then 1 else 0))

def line (T : (J → α) → ℤ) (i : J) : Prop := ∀ x, ∑ u,T (update x i u)=0

def pin (T : (J → α) → ℤ) (i : J) (u : α) (x : J → α) := if x i=u then T x else 0

theorem mem_vals : u ∈ vals T i ↔ ∃ x,T x≠0 ∧ x i=u := by simp [vals]

theorem val_of {x : J → α} (nz : T x ≠ 0) (i : J) : x i ∈ vals T i :=
  mem_vals.mpr ⟨x,nz,rfl⟩

theorem pin_nz (h : u ∈ vals T i) : ∃ x,pin T i u x≠0 := by
  obtain ⟨x,n,e⟩ := mem_vals.mp h
  exact ⟨x,by simpa only [pin,e,if_true]⟩

omit [Fintype J] in
theorem pin_line {j : J} (ne : j≠i) (z : line T j) (u : α) : line (pin T i u) j := by
  intro x
  by_cases eq : x i=u
  · simpa only [pin,update_of_ne ne.symm,eq,if_true] using z x
  simp [pin,update_of_ne ne.symm,eq]

omit [Fintype J] in
theorem next_value (z : line T i) {x : J → α} (n : T x ≠ 0) :
    ∃ u,u≠x i ∧ T (update x i u) ≠ 0 := by
  by_contra! h
  have t := z x
  rw [sum_eq_single (x i) (fun u _ nu => h u nu) (fun m => (m (mem_univ _)).elim),
    update_eq_self] at t
  exact n t

theorem atLeastTwo (nz : ∃ x,T x≠0) (z : line T i) : 2 ≤ (vals T i).card := by
  obtain ⟨x,n⟩ := nz
  obtain ⟨v,ne,h⟩ := next_value z n
  exact one_lt_card.mpr ⟨v,by simpa only [update_self] using val_of h i,_,val_of n i,ne⟩

theorem mass_split (T : (J → α) → ℤ) (i : J) :
    mass T = ∑ u ∈ vals T i,mass (pin T i u) := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : T x = 0
  · simp [pin,h]
  simp [pin,apply_ite Int.natAbs,val_of h i]

end DirectBox52
#print axioms DirectBox52.mem_vals
#print axioms DirectBox52.val_of
#print axioms DirectBox52.pin_nz
#print axioms DirectBox52.pin_line
#print axioms DirectBox52.next_value
#print axioms DirectBox52.atLeastTwo
#print axioms DirectBox52.mass_split

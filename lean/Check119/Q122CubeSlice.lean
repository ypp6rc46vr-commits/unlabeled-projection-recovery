import Check119.Background
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Dimension.DivisionRing
namespace Cube122
noncomputable section
open Finset
variable {E J : Type} [AddCommGroup E] [Module ℝ E]
def Axes (u v w : E) := ∀ a b c : ℝ,a • u + b • v + c • w = 0 → a=0 ∧ b=0 ∧ c=0
def Moves (P : J → E) (u : E) := ∀ i,∃ j,∃ a : ℝ,a ≠ 0 ∧ P j-P i = a • u

variable {u v w : E} {P : J → E}
theorem Axes.cyc (ax : Axes u v w) : Axes v w u := by
  intro a b c e
  obtain ⟨r,s,t⟩ := ax c a b (by rw [←e];abel)
  exact ⟨s,t,r⟩

theorem Axes.unique (ax : Axes u v w) {a b c d e f : ℝ}
    (q : a • u + b • v + c • w = d • u + e • v + f • w) : a=d ∧ b=e ∧ c=f := by
  have h := ax (a-d) (b-e) (c-f) (by
    calc
      _ = (a • u + b • v + c • w)-(d • u + e • v + f • w) := by module
      _ = 0 := sub_eq_zero.mpr q)
  simpa [sub_eq_zero] using h

theorem Axes.two (ax : Axes u v w) {a b c d : ℝ}
    (q : a • v + b • w = c • v + d • w) : a=c ∧ b=d :=
  (ax.unique (a:=0) (b:=a) (c:=b) (d:=0) (e:=c) (f:=d) (by simpa using q)).2

def On (P : J → E) (v w : E) (i j : J) := ∃ a b : ℝ,P j-P i=a • v+b • w
variable [Fintype J]
open Classical in
def slice (P : J → E) (v w : E) (i : J) := univ.filter (On P v w i)

theorem mem_slice (i j : J) : j ∈ slice P v w i ↔ On P v w i j := by simp [slice]

theorem four (ax : Axes u v w) (mv : Moves P v) (mw : Moves P w) (i : J) :
    4 ≤ (slice P v w i).card := by
  classical
  obtain ⟨j,a,ha,ja⟩ := mv i
  obtain ⟨k,b,hb,kb⟩ := mw i
  obtain ⟨l,c,hc,lc⟩ := mw j
  have z : P i-P i=(0:ℝ) • v+(0:ℝ) • w := by simp
  have g : P j-P i=a • v+(0:ℝ) • w := by simpa using ja
  have h : P k-P i=(0:ℝ) • v+b • w := by simpa using kb
  have t : P l-P i=a • v+c • w := by rw [←ja,←lc];abel
  have ij : i≠j := by intro e;rw [←e] at g;exact ha (ax.two (g.symm.trans z)).1
  have ik : i≠k := by intro e;rw [←e] at h;exact hb (ax.two (h.symm.trans z)).2
  have il : i≠l := by intro e;rw [←e] at t;exact ha (ax.two (t.symm.trans z)).1
  have jk : j≠k := by intro e;rw [e] at g;exact ha (ax.two (g.symm.trans h)).1
  have jl : j≠l := by intro e;rw [e] at g;exact hc (ax.two (t.symm.trans g)).2
  have kl : k≠l := by intro e;rw [e] at h;exact ha (ax.two (t.symm.trans h)).1
  have sub : ({i,j,k,l} : Finset J) ⊆ slice P v w i := by
    intro x hx
    rw [mem_slice]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨_,_,z⟩
    · exact ⟨_,_,g⟩
    · exact ⟨_,_,h⟩
    exact ⟨_,_,t⟩
  simpa [ij,ik,il,jk,jl,kl] using card_le_card sub

theorem binary (ax : Axes u v w) (mv : Moves P v) (mw : Moves P w)
    (size : Fintype.card J=8) {i j : J} {a : ℝ} (ha : a≠0) (e : P j-P i=a • u)
    (k : J) : ∃ x y z : ℝ,(x=0 ∨ x=a) ∧ P k-P i=x • u+y • v+z • w := by
  classical
  have dis : Disjoint (slice P v w i) (slice P v w j) := by
    apply disjoint_left.mpr
    intro l hl hm
    obtain ⟨b,c,h⟩ := (mem_slice _ _).mp hl
    obtain ⟨d,f,q⟩ := (mem_slice _ _).mp hm
    exact ha (ax a (d-b) (f-c) (by
      calc
        _ = a • u+(d • v+f • w)-(b • v+c • w) := by module
        _ = 0 := by rw [←e,←q,←h];abel)).1
  have full : slice P v w i ∪ slice P v w j = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint dis]
    have lb := four ax mv mw i
    have rb := four ax mv mw j
    have le := card_le_univ (slice P v w i ∪ slice P v w j)
    rw [card_union_of_disjoint dis] at le
    omega
  have m : k ∈ slice P v w i ∪ slice P v w j := by rw [full];simp
  rcases mem_union.mp m with h|h
  · obtain ⟨y,z,t⟩ := (mem_slice _ _).mp h
    exact ⟨0,y,z,Or.inl rfl,by simpa using t⟩
  obtain ⟨y,z,t⟩ := (mem_slice _ _).mp h
  exact ⟨a,y,z,Or.inr rfl,by rw [add_assoc,←t,←e];abel⟩
end
end Cube122
#print axioms Cube122.four
#print axioms Cube122.binary

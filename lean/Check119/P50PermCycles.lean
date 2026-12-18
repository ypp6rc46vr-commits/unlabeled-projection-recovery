import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith
namespace P50Perm
open Finset Equiv

abbrev Label := Fin 5
abbrev Row := Perm Label
def fixed (p : Row) := univ.filter (fun x => p x = x)
def cycles (p : Row) := p.cycleType.card + (fixed p).card

theorem fixed_size (p : Row) : (fixed p).card + p.cycleType.sum = 5 := by
  rw [Perm.sum_cycleType]
  have a : p.support = univ.filter (fun x => ¬p x = x) := by ext; simp
  rw [a,fixed,filter_card_add_filter_neg_card_eq_card,card_univ,Fintype.card_fin]

theorem double_le (s : Multiset ℕ) (h : ∀ x ∈ s, 2 ≤ x) : s.card * 2 ≤ s.sum := by
  have a := Multiset.sum_map_le_sum_map (s:=s) (fun _ => 2) id h
  simpa only [Multiset.map_const',Multiset.sum_replicate,smul_eq_mul,Multiset.map_id] using a

theorem fixed_lower (p : Row) (h : 3 ≤ cycles p) : 1 ≤ (fixed p).card := by
  have e := double_le p.cycleType fun _ x => Perm.two_le_of_mem_cycleType x
  have s := fixed_size p
  unfold cycles at h
  omega

theorem inv_of_one (p : Row) (h : 3 ≤ cycles p) (n : (fixed p).card = 1) :
    Function.Involutive p := by
  have k : p^2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,←Perm.lcm_cycleType,Multiset.lcm_dvd]
    intro b hb
    have hb' := Perm.two_le_of_mem_cycleType hb
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hb
    have hl := double_le s fun x hx => Perm.two_le_of_mem_cycleType (σ:=p)
      (hs.symm ▸ Multiset.mem_cons_of_mem hx)
    have y := fixed_size p
    unfold cycles at h
    rw [hs,Multiset.card_cons] at h
    rw [hs,Multiset.sum_cons] at y
    rw [show b = 2 by omega]
  intro x
  change (p*p) x = x
  rw [←pow_two,k,Perm.one_apply]

theorem agree {p q : Row} (h : 3 ≤ cycles (p⁻¹*q)) : ∃ x, p x = q x := by
  obtain ⟨x,hx⟩ := card_pos.mp (fixed_lower _ h)
  exact ⟨x,(Perm.inv_eq_iff_eq.mp (mem_filter.mp hx).2).symm⟩

theorem fixed_single {p : Row} (n : (fixed p).card=1) : ∃! x, p x=x := by
  obtain ⟨x,hx⟩ := card_eq_one.mp n
  have k (y) : p y = y ↔ y = x := by
    have z : y ∈ fixed p ↔ y ∈ ({x} : Finset Label) := by rw [hx]
    simpa [fixed] using z
  exact ⟨x,(k x).mpr rfl,fun y => (k y).mp⟩

end P50Perm
#print axioms P50Perm.fixed_size
#print axioms P50Perm.double_le
#print axioms P50Perm.fixed_lower
#print axioms P50Perm.inv_of_one
#print axioms P50Perm.agree
#print axioms P50Perm.fixed_single

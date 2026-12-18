import Check119.Hex52Two
import Check119.P50PermDim
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HexAxis52
open Hex52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}
variable {g h : Perm 5}

theorem common (r : rank X Y g=1) (n : ¬ line X Y g ≤ line X Y h)
    {x : Vec d} (a : x ∈ line X Y g) (b : x ∈ line X Y h) : x=0 := by
  by_contra ne
  have l : span ℝ {x} ≤ line X Y g := (span_singleton_le_iff_mem _ _).mpr a
  apply n
  rw [←eq_of_le_of_finrank_eq l ((finrank_span_singleton ne).trans r.symm)]
  exact (span_singleton_le_iff_mem _ _).mpr b

theorem separate (c : Case v X Y σ) (r : rank X Y g=1)
    (n : ¬ line X Y g ≤ line X Y h) : ∀ j,g j ≠ h j := by
  intro j e
  have q : diff X Y g j = diff X Y h j := by simp [diff,e]
  have z := common r n (show diff X Y g j ∈ line X Y g from subset_span (Set.mem_range_self _))
    (by rw [q];exact subset_span (Set.mem_range_self _))
  exact c.off _ _ (sub_eq_zero.mp z)

theorem limit (sep : ∀ j,g j ≠ h j) : count (L g ⊓ L h) ≤ 3 := by
  have h : 2 * count (L g ⊓ L h) ≤ 6 := (P50Perm.disjoint_formula g h sep).1
  omega

theorem invol (sep : ∀ j,g j ≠ h j) (dim : 3≤count (L g ⊓ L h)) :
    Function.Involutive (g⁻¹*h) := by
  open Equiv.Perm in
    have z : P50Perm.fixes (g⁻¹*h) = ∅ := by
      ext i
      simp [P50Perm.fixes,inv_eq_iff_eq,(sep i).symm]
    have u : (g⁻¹*h).support = univ := by
      ext i
      simp [inv_eq_iff_eq,(sep i).symm]
    have sum : (g⁻¹*h).cycleType.sum = 6 := by rw [sum_cycleType,u,card_univ,Fintype.card_fin]
    rw [count,P50Perm.dim_joint,z,card_empty,add_zero] at dim
    have k : (g⁻¹*h)^2 = 1 := by
      rw [←orderOf_dvd_iff_pow_eq_one,←lcm_cycleType,Multiset.lcm_dvd]
      intro b hb
      have q := two_le_of_mem_cycleType hb
      obtain ⟨s,e⟩ := Multiset.exists_cons_of_mem hb
      have bound := P50Perm.double_le s fun _ hx => two_le_of_mem_cycleType (σ:=g⁻¹*h)
        (e.symm ▸ Multiset.mem_cons_of_mem hx)
      rw [e,Multiset.card_cons] at dim
      rw [e,Multiset.sum_cons] at sum
      rw [show b=2 by omega]
    intro x
    change ((g⁻¹*h)*(g⁻¹*h)) x=x
    rw [←pow_two,k,one_apply]

theorem opposite (a : rank X Y g=1) (n : ¬line X Y g ≤ line X Y h)
    (inv : Function.Involutive (g⁻¹*h)) (x : Fin 6) :
    diff X Y g ((g⁻¹*h) x) = -diff X Y g x := by
  let y := (g⁻¹*h) x
  have p : h x=g y := (Equiv.Perm.inv_eq_iff_eq.mp (show g⁻¹ (h x)=y from rfl))
  have q : h y=g x := (Equiv.Perm.inv_eq_iff_eq.mp (inv x))
  have eq : diff X Y g y + diff X Y g x = diff X Y h y + diff X Y h x := by
    unfold diff
    rw [p,q]
    abel
  apply eq_neg_of_add_eq_zero_left
  apply common a n
  · exact (line X Y g).add_mem (subset_span (Set.mem_range_self _)) (subset_span (Set.mem_range_self _))
  change diff X Y g y + diff X Y g x ∈ _
  rw [eq]
  exact (line X Y h).add_mem (subset_span (Set.mem_range_self _)) (subset_span (Set.mem_range_self _))

end
end HexAxis52
#print axioms HexAxis52.common
#print axioms HexAxis52.separate
#print axioms HexAxis52.limit
#print axioms HexAxis52.invol
#print axioms HexAxis52.opposite

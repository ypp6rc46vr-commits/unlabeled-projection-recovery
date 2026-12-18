import Check119.Triple51Select
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Triple51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B C H : Sub}
open Finset
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → P50.Perm 4}

theorem pair_plus (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (big : 3*S.card+2>5*(d-1)) (pos : S.Nonempty) :
    ∃ i ∈ S,∃ j ∈ S,count (L (σ i) ⊓ L (σ j)) ≤ 3 := by
  classical
  obtain ⟨i,hi⟩ := pos
  by_contra! no
  have lb (j) (hj : j ∈ S) :
      3+(if j=i then 2 else 0) ≤ buys (σ i) (σ j) := by
    have a := buys_bound (σ i) (σ j)
    have t : 3 < meet (σ i) (σ j) := no i hi j hj
    by_cases e : j=i
    · subst j;rw [meets_self] at a;rw [if_pos rfl];omega
    rw [if_neg e]
    omega
  have q := (sum_le_sum lb).trans (buys_total edge S (σ i))
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hi] at q
  omega

theorem pair (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (big : 3*S.card>5*(d-1)) :
    ∃ i ∈ S,∃ j ∈ S,count (L (σ i) ⊓ L (σ j)) ≤ 3 :=
  pair_plus edge S (by omega) (card_pos.mp (by omega))

end
end Triple51
#print axioms Triple51.pair_plus
#print axioms Triple51.pair

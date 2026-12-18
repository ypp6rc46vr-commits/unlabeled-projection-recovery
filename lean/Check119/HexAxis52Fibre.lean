import Check119.HexAxis52Pair
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HexAxis52
open Hex52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}
variable {g h : Perm 5}

def fiber (x : Fin 6 → Vec d) (u : Vec d) := univ.filter fun j => x j=u
def layer (x : Fin 6 → Vec d) (u : Vec d) := fiber x u ∪ fiber x (-u)

theorem mem_fiber (x : Fin 6 → Vec d) (u : Vec d) (j) : j ∈ fiber x u ↔ x j=u := by
  simp [fiber]

theorem mem_layer (x : Fin 6 → Vec d) (u : Vec d) (j) :
    j ∈ layer x u ↔ x j=u ∨ x j= -u := by
  simp only [layer,mem_union,mem_fiber]

theorem uniform (x : Fin 6 → Vec d) (ne : ∀ a,x a≠0)
    (two : ∀ a,2≤(fiber x (-x a)).card) : ∃ u : Vec d,u≠0 ∧ ∀ a,x a=u ∨ x a= -u := by
  have big (a) : 4 ≤ (layer x (x a)).card := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(fiber x (-x a)).card from (by have := two a;omega))
    have q := two b
    rw [(mem_fiber _ _ _).mp hb,neg_neg] at q
    have e : Disjoint (fiber x (x a)) (fiber x (-x a)) := by
      apply disjoint_left.mpr
      intro j hj hk
      exact (neg_ne_self ℝ _).mpr (ne a)
        (((mem_fiber _ _ _).mp hk).symm.trans ((mem_fiber _ _ _).mp hj))
    rw [layer,card_union_of_disjoint e]
    have := two a
    omega
  refine ⟨x 0,ne 0,fun a => ?_⟩
  by_contra n
  have e : Disjoint (layer x (x a)) (layer x (x 0)) := by
    apply disjoint_left.mpr
    intro j h k
    rcases (mem_layer _ _ _).mp h with p|p <;> rcases (mem_layer _ _ _).mp k with q|q
    · exact n (.inl (p.symm.trans q))
    · exact n (.inr (p.symm.trans q))
    · exact n (.inr (neg_eq_iff_eq_neg.mp (p.symm.trans q)))
    exact n (.inl (neg_injective (p.symm.trans q)))
  have t := card_le_univ (layer x (x a) ∪ layer x (x 0))
  rw [card_union_of_disjoint e,Fintype.card_fin] at t
  have := big a;have := big 0;omega

theorem repeated (c : Case v X Y σ) (g : Perm 5) (S : Finset I)
    (big : d-1 < S.card)
    (opp : ∀ i ∈ S,∀ a,diff X Y g ((g⁻¹ * σ i) a)= -diff X Y g a) :
    ∃ u : Vec d,u≠0 ∧ ∀ a,diff X Y g a=u ∨ diff X Y g a= -u := by
  apply uniform (diff X Y g) (fun _ => sub_ne_zero.mpr (c.off _ _))
  intro a
  by_contra! small
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt big)
  have key (j) (hj : j ∈ S) := (mem_fiber _ _ _).mpr (opp j hj a)
  have sub : S ⊆ (univ.filter fun j => σ j a = σ i a) := by
    intro j hj
    have eq := card_le_one.mp (show (fiber (diff X Y g) (-diff X Y g a)).card≤1 by omega)
      _ (key j hj) _ (key i hi)
    exact mem_filter.mpr ⟨mem_univ _,g.symm.injective eq⟩
  exact big.not_ge ((card_le_card sub).trans (c.edge a (σ i a)))

theorem three_pairs (c : Case v X Y σ) (r : dim X Y=5)
    (a : rank X Y g=1) (b : rank X Y h=2) (n : ¬ line X Y g ≤ line X Y h) :
    ∀ x,diff X Y g ((g⁻¹*h) x) = -diff X Y g x := by
  obtain ⟨_,j,_,_,t,_⟩ := two_bound c g h
  have := count_dual X Y g
  have := count_dual X Y h
  exact opposite a n (invol (separate c a n) (by omega))

end
end HexAxis52
#print axioms HexAxis52.mem_fiber
#print axioms HexAxis52.mem_layer
#print axioms HexAxis52.uniform
#print axioms HexAxis52.repeated
#print axioms HexAxis52.three_pairs

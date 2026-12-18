import Check119.Hept52Overlap
set_option maxHeartbeats 1000000
namespace Pack52
open Finset Equiv Equiv.Perm
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → R}

theorem covers {p q : R} (d : (moves p q).card ≤ 4)
    (a : 4 ≤ p.support.card) (b : q.support.card=2) :
    p.support.card ≤ 6 ∧ q.support ⊆ p.support := by
  obtain ⟨u,v,_⟩ := overlap d
  have z := card_le_card (show p.support ∩ q.support ⊆ q.support from inter_subset_right)
  have sz : (p.support ∩ q.support).card=2 := by omega
  have e := eq_of_subset_of_card_le (show p.support ∩ q.support ⊆ q.support from inter_subset_right) (by omega)
  exact ⟨by omega,by rw [←e];exact inter_subset_left⟩

theorem tally (edges : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (A : Finset Lbl) (p : R) (k : ℕ)
    (many : ∀ i ∈ S,k ≤ (A.filter (fun x => σ i x=p x)).card) :
    S.card * k ≤ A.card * (d-1) := by
  calc
    _ = ∑ _i ∈ S,k := by simp
    _ ≤ ∑ i ∈ S,(A.filter (fun x => σ i x=p x)).card := sum_le_sum many
    _ = ∑ x ∈ A,(S.filter fun i => σ i x=p x).card := by
      calc
        _ = ∑ i ∈ S, ∑ x ∈ A, if σ i x=p x then 1 else 0 := by simp
        _ = _ := by rw [sum_comm];simp
    _ ≤ ∑ _x ∈ A,(d-1) := sum_le_sum fun x _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (edges x _)
    _ = _ := by simp

theorem anchors (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (odd : ∀ i ∈ S,sign (σ i) = -1)
    (a b c : R) (two : a.support.card=2) (twob : b.support.card=2) (twoc : c.support.card=2)
    (ab : Disjoint a.support b.support) (ac : Disjoint a.support c.support) (bc : Disjoint b.support c.support)
    (near : ∀ i ∈ S,(moves (σ i) a).card ≤ 4 ∧ (moves (σ i) b).card ≤ 4 ∧ (moves (σ i) c).card ≤ 4) :
    5*S.card ≤ 7*(d-1) := by
  let T := a.support ∪ b.support ∪ c.support
  have sz : T.card=6 := by
    unfold T
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab,two,twob,twoc]
  have classify (i) (hi : i ∈ S) : (σ i).support.card ≤ 2 ∨ (σ i).support=T := by
    by_cases t : (σ i).support.card ≤ 2
    · exact Or.inl t
    have u : (σ i).support.card ≠ 3 := by
      intro e
      have g := (card_support_eq_three_iff.mp e).sign
      rw [odd i hi] at g
      exact (by decide : (-1:ℤˣ)≠1) g
    have z : 4 ≤ (σ i).support.card := by omega
    obtain ⟨ea,eb,ec⟩ := near i hi
    obtain ⟨l,sa⟩ := covers ea z two
    have sb := (covers eb z twob).2
    have sc := (covers ec z twoc).2
    exact Or.inr (eq_of_subset_of_card_le (show T ⊆ (σ i).support from
      union_subset (union_subset sa sb) sc) (by omega)).symm
  by_cases ex : ∃ i ∈ S,(σ i).support=T
  · obtain ⟨i,hi,e⟩ := ex
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<Tᶜ.card by rw [card_compl,sz];simp [Lbl])
    have sub : S ⊆ univ.filter fun j => σ j x=x := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,notMem_support.mp ?_⟩
      have h : (σ j).support ⊆ T := by
        rcases classify j hj with l|h
        · have u := (overlap (small i hi j hj)).1
          rw [e,sz] at u
          have w := card_le_card (show T ∩ (σ j).support ⊆ (σ j).support from inter_subset_right)
          have o := eq_of_subset_of_card_le (show T ∩ (σ j).support ⊆ (σ j).support from inter_subset_right) (by omega)
          exact o.ge.trans inter_subset_left
        exact h.le
      exact fun t => (mem_compl.mp hx) (h t)
    have := (card_le_card sub).trans (edge x x)
    omega
  push Not at ex
  have ub := tally edge S univ 1 5 (by
    intro i hi
    have t := (classify i hi).resolve_right (ex i hi)
    have e : (univ.filter fun x => σ i x = (1:R) x)=(σ i).supportᶜ := by ext x;simp
    rw [e,card_compl,Fintype.card_fin];omega)
  rw [card_univ,Fintype.card_fin] at ub
  omega
end Pack52

import Check119.Pack53Split
set_option maxHeartbeats 1000000
namespace Pack53
open Pack52 Finset Equiv Equiv.Perm
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → R} {p q : R}

def shorts (σ : I → R) (S : Finset I) :=
  S.biUnion fun i => if (σ i).support.card=2 then (σ i).support else ∅

omit [Fintype I] in
theorem enter {S : Finset I} {i : I} (hi : i ∈ S) (two : (σ i).support.card=2) :
    (σ i).support ⊆ shorts σ S :=
  fun _ h => mem_biUnion.mpr ⟨i,hi,by rwa [if_pos two]⟩

theorem bounded (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (odd : ∀ i ∈ S,sign (σ i)= -1) (short : ∃ i ∈ S,(σ i).support.card=2)
    (big : 7*(d-1)<5*S.card) : (shorts σ S).card ≤ 5 := by
  have alt (i) (hi : i ∈ S) : (σ i).support.card=2 ∨
      (shorts σ S ⊆ (σ i).support ∧ (σ i).support.card ≤ 6) := by
    by_cases m : (σ i).support.card<4
    · exact Or.inl (odd_two (odd i hi) m)
    obtain ⟨j,hj,t⟩ := short
    refine Or.inr ⟨?_,(covers (small i hi j hj) (by omega) t).1⟩
    intro x hx
    obtain ⟨k,hk,w⟩ := mem_biUnion.mp hx
    split at w
    next b => exact (covers (small i hi k hk) (by omega) b).2 w
    simp at w
  obtain ⟨i,hi,l⟩ : ∃ i ∈ S,(σ i).support.card ≠ 2 := by
    by_contra! all
    have w := tally edge S univ 1 5 (by
      intro j hj
      have t : (univ.filter fun x => σ j x = (1:R) x)=(σ j).supportᶜ := by ext x;simp
      rw [t,card_compl,Fintype.card_fin,all j hj])
    rw [card_univ,Fintype.card_fin] at w
    omega
  have z := (alt i hi).resolve_left l
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(σ i).supportᶜ.card by
    rw [card_compl,Fintype.card_fin];omega)
  by_contra! large
  have sub : S ⊆ univ.filter fun j => σ j x=x := by
    intro j hj
    have incl : (σ j).support ⊆ shorts σ S := by
      rcases alt j hj with a|⟨u,v⟩
      · exact enter hj a
      exact (eq_of_subset_of_card_le u (by omega)).ge
    exact mem_filter.mpr ⟨mem_univ _,notMem_support.mp (fun t => mem_compl.mp hx (z.1 (incl t)))⟩
  have := (card_le_card sub).trans (edge x x)
  omega

theorem groups (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (even : ∀ i ∈ S,sign (σ i)=1) (o : I) (ho : o ∈ S) (e : σ o=1)
    (i : I) (hi : i ∈ S) (m : (σ i).support.card=4)
    (big : 7*(d-1)<5*S.card) (a : R) (t : a.support.card=2)
    (pa : ∀ x ∈ a.support,σ i x=a x) :
    let B := shorts (fun j => a⁻¹*σ j) S
    B.card ≤ 5 ∧ (σ i).support ⊆ B := by
  intro B
  let f := fun j => a⁻¹*σ j
  have inv : a⁻¹=a := by obtain ⟨x,y,_,eq⟩ := card_support_eq_two.mp t;rw [eq,swap_inv]
  have h : f o=a := by simp [f,e,inv]
  have t' : (f o).support.card=2 := by rw [h,t]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<a.support.card by omega)
  have u : (f i).support.card=2 := near_swap (even i hi) m.le t hx (pa x hx)
  have ga : a.support ⊆ B := h ▸ (show (f o).support ⊆ B from enter ho t')
  have gb : (f i).support ⊆ B := enter hi u
  refine ⟨bounded (σ:=f) (change_edge edge a) S ?_ ?_ ⟨o,ho,t'⟩ big,?_⟩
  · intro j hj k hk;unfold f;rw [left];exact small j hj k hk
  · intro j hj;unfold f;rw [inv,map_mul,even j hj,mul_one,(card_support_eq_two.mp t).sign_eq]
  have sub : (σ i).support ⊆ a.support ∪ (f i).support := by
    have w := support_mul_le a (f i)
    rw [show a * f i=σ i from mul_inv_cancel_left _ _] at w
    exact w
  exact sub.trans (union_subset ga gb)
end Pack53

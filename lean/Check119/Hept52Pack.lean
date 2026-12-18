import Check119.Hept52Anchor
set_option maxHeartbeats 1500000
namespace Pack52
open Finset Equiv Equiv.Perm
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → R}

theorem change_edge (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (p : R) (a b : Lbl) : (univ.filter fun i => (p⁻¹*σ i) a=b).card ≤ d-1 := by
  simpa only [mul_apply,Equiv.Perm.inv_eq_iff_eq] using edge a (p b)

theorem rooted (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (even : ∀ i ∈ S,sign (σ i)=1) (o : I) (ho : o ∈ S) (e : σ o=1) :
    2*S.card ≤ 3*(d-1) := by
  by_contra! big
  obtain ⟨i,hi,maxi⟩ := exists_max_image S (fun i => (σ i).support.card) ⟨o,ho⟩
  let p := σ i
  have lim : p.support.card ≤ 4 := by simpa only [e,only] using small i hi o ho
  have m : 3 ≤ p.support.card := by
    by_contra! lo
    have w := tally edge S univ 1 5 (by
      intro j hj
      have r : (σ j).support.card ≤ p.support.card := maxi j hj
      have t : (univ.filter fun x => σ j x = (1:R) x)=(σ j).supportᶜ := by ext x;simp
      rw [t,card_compl,Fintype.card_fin];omega)
    rw [card_univ,Fintype.card_fin] at w
    omega
  obtain ⟨j,hj,sz⟩ : ∃ j ∈ S,2 ≤ ((σ j).support \ p.support).card := by
    by_contra! h
    let A := p.supportᶜ
    have size : A.card=7-p.support.card := by rw [card_compl,Fintype.card_fin]
    have w := tally edge S A 1 (A.card-1) (by
      intro j hj
      have t : A.filter (fun x => σ j x = (1:R) x) = A \ (σ j).support := by ext x;simp
      have u : A ∩ (σ j).support = (σ j).support \ p.support := by ext x;simp [A,and_comm]
      have v := card_sdiff_add_card_inter A (σ j).support
      rw [u] at v
      rw [t]
      have := h j hj;omega)
    have : A.card=3 ∨ A.card=4 := by omega
    rcases this with u|u <;> rw [u] at w <;> omega
  obtain ⟨h,ha,hb,hc,ab,ac,bc⟩ := center (small i hi j hj) m lim (maxi j hj) sz
  let f (l) := h⁻¹ * σ l
  have hh : h⁻¹=h := by
    obtain ⟨x,y,_,eq⟩ := card_support_eq_two.mp ha
    rw [eq,swap_inv]
  have ho' : f o=h := by rw [show f o=h⁻¹*σ o from rfl,e,mul_one,hh]
  have s (x) (hx : x ∈ S) (y) (hy : y ∈ S) : (moves (f x) (f y)).card ≤ 4 := by
    unfold f;rw [left];exact small x hx y hy
  have sign' (l) (hl : l ∈ S) : sign (f l)= -1 := by
    unfold f
    rw [hh,map_mul,even l hl,mul_one,(card_support_eq_two.mp ha).sign_eq]
  have w := anchors (σ:=f) (change_edge edge h) S s sign' h (f i) (f j) ha hb hc ab ac bc
    (fun l hl => ⟨by rw [←ho'];exact s l hl o ho,s l hl i hi,s l hl j hj⟩)
  omega

theorem uniform (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (same : ∀ i ∈ S,∀ j ∈ S,sign (σ i)=sign (σ j)) :
    2*S.card ≤ 3*(d-1) := by
  rcases S.eq_empty_or_nonempty with h|⟨o,ho⟩
  · simp [h]
  apply rooted (σ:=fun i => (σ o)⁻¹ * σ i) (change_edge edge (σ o)) S _ _ o ho (inv_mul_cancel _)
  · intro i hi j hj
    rw [left]
    exact small i hi j hj
  intro i hi
  rw [map_mul,map_inv,same i hi o ho,inv_mul_cancel]
end Pack52

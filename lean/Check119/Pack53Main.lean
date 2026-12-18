import Check119.Pack53Odd
set_option maxHeartbeats 1500000
namespace Pack53
open Pack52 Finset Equiv Equiv.Perm
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → R} {p q : R}

theorem large_support (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (even : ∀ i ∈ S,sign (σ i)=1) (o : I) (ho : o ∈ S) (e : σ o=1)
    (i : I) (hi : i ∈ S) (m : (σ i).support.card=4) : 5*S.card ≤ 7*(d-1) := by
  by_contra! big
  obtain ⟨a,b,u,v,p,pa,pb⟩ := decompose (even i hi) m
  let A := shorts (fun j => a⁻¹*σ j) S
  let B := shorts (fun j => b⁻¹*σ j) S
  obtain ⟨ua,sa⟩ : A.card ≤ 5 ∧ (σ i).support ⊆ A := groups edge S small even o ho e i hi m big a u pa
  obtain ⟨ub,sb⟩ : B.card ≤ 5 ∧ (σ i).support ⊆ B := groups edge S small even o ho e i hi m big b v pb
  have t := card_le_card (subset_inter sa sb)
  have c := card_union_add_card_inter A B
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(A ∪ B)ᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  have n : x ∉ (σ i).support := fun z => mem_compl.mp hx (mem_union_left _ (sa z))
  have sub : S ⊆ univ.filter fun j => σ j x=x := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra ne
    obtain ⟨y,hy,f⟩ := outside m (small i hi j hj) x n (mem_support.mpr ne)
    have size : (σ j).support.card ≤ 4 := by simpa only [e,only] using small j hj o ho
    have move (r : R) (h : x ∉ r.support) : x ∈ (r⁻¹*σ j).support := by
      rw [mem_support,mul_apply,Ne,Equiv.Perm.inv_eq_iff_eq,notMem_support.mp h]
      exact ne
    apply mem_compl.mp hx
    rw [p] at hy n
    rcases mem_union.mp hy with h|h
    · have q := near_swap (even j hj) size u h (f.trans (pa _ h))
      exact mem_union_left B (enter (σ:=fun j => a⁻¹*σ j) hj q (move a (fun z => n (mem_union_left _ z))))
    have q := near_swap (even j hj) size v h (f.trans (pb _ h))
    exact mem_union_right A (enter (σ:=fun j => b⁻¹*σ j) hj q (move b (fun z => n (mem_union_right _ z))))
  have := (card_le_card sub).trans (edge x x)
  omega

theorem rooted (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (even : ∀ i ∈ S,sign (σ i)=1) (o : I) (ho : o ∈ S) (e : σ o=1) :
    5*S.card ≤ 7*(d-1) := by
  obtain ⟨i,hi,maxi⟩ := exists_max_image S (fun i => (σ i).support.card) ⟨o,ho⟩
  let p := σ i
  have lim : p.support.card ≤ 4 := by simpa only [e,only] using small i hi o ho
  rcases lim.lt_or_eq with a|a
  · by_cases m : p.support.card<3
    · have w := tally edge S univ 1 5 (by
        intro j hj
        have r : (σ j).support.card ≤ p.support.card := maxi j hj
        have t : (univ.filter fun x => σ j x = (1:R) x)=(σ j).supportᶜ := by ext x;simp
        rw [t,card_compl,Fintype.card_fin];omega)
      rw [card_univ,Fintype.card_fin] at w
      omega
    let A := p.supportᶜ
    have sz : A.card=4 := by rw [card_compl,Fintype.card_fin];omega
    have w := tally edge S A 1 3 (by
      intro j hj
      have r : (σ j).support.card ≤ p.support.card := maxi j hj
      have t : A.filter (fun x => σ j x = (1:R) x) = A \ (σ j).support := by ext x;simp
      have u : A ∩ (σ j).support = (σ j).support \ p.support := by ext x;simp [A,and_comm]
      have v := card_sdiff_add_card_inter A (σ j).support
      rw [u] at v
      have l := card_sdiff_add_card_inter (σ j).support p.support
      rw [inter_comm] at l
      have h := (overlap (p:=p) (small i hi j hj)).2.1
      rw [t];omega)
    rw [sz] at w
    omega
  exact large_support edge S small even o ho e i hi a
theorem uniform (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (small : ∀ i ∈ S,∀ j ∈ S,(moves (σ i) (σ j)).card ≤ 4)
    (same : ∀ i ∈ S,∀ j ∈ S,sign (σ i)=sign (σ j)) :
    5*S.card ≤ 7*(d-1) := by
  rcases S.eq_empty_or_nonempty with h|⟨o,ho⟩
  · simp [h]
  apply Pack53.rooted (σ:=fun i => (σ o)⁻¹ * σ i) (change_edge edge (σ o)) S _ _ o ho (inv_mul_cancel _)
  · intro i hi j hj
    rw [left]
    exact small i hi j hj
  intro i hi
  rw [map_mul,map_inv,same i hi o ho,inv_mul_cancel]
theorem packing (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (near : ∀ i ∈ S,∀ j ∈ S,4 ≤ Hept52.meet (σ i) (σ j)) :
    5*S.card ≤ 14*(d-1) := by
  let q (i) := Equiv.Perm.sign (σ i)=1
  have per (T : Finset I) (sub : T ⊆ S) (same : ∀ i ∈ T,∀ j ∈ T,Equiv.Perm.sign (σ i)=Equiv.Perm.sign (σ j)) :
      5*T.card ≤ 7*(d-1) :=
    Pack53.uniform edge T (fun i hi j hj => Hept52.close _ _ (near i (sub hi) j (sub hj)) (same i hi j hj)) same
  have p := per (S.filter q) (filter_subset _ _) (fun i hi j hj =>
    Eq.trans (show Equiv.Perm.sign (σ i)=1 from (mem_filter.mp hi).2) (Eq.symm (mem_filter.mp hj).2))
  have z := per (S.filter fun i => ¬q i) (filter_subset _ _) (fun i hi j hj =>
    ((Int.units_eq_one_or _).resolve_left (mem_filter.mp hi).2).trans
      ((Int.units_eq_one_or _).resolve_left (mem_filter.mp hj).2).symm)
  have : (S.filter q).card + (S.filter fun i => ¬q i).card = S.card := filter_card_add_filter_neg_card_eq_card q
  omega
end Pack53

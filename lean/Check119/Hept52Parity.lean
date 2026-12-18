import Check119.Hept52Pack
set_option maxHeartbeats 900000
namespace Hept52
open P50 Finset
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → Perm 6}
theorem parity (g h : P50.Perm 6) :
    Equiv.Perm.sign (g⁻¹*h) = (-1:ℤˣ)^(7+meet g h) := by
  let p := g⁻¹*h
  have q : meet g h = p.cycleType.card + (P50Perm.fixes p).card := P50Perm.dim_joint _ _
  have e := fixed_size p
  change Equiv.Perm.sign p = _
  rw [Equiv.Perm.sign_of_cycleType,q,show 7+(p.cycleType.card+(P50Perm.fixes p).card) =
    p.cycleType.sum + p.cycleType.card + 2*(P50Perm.fixes p).card by omega,
      pow_add _ _ (2*(P50Perm.fixes p).card),pow_mul]
  simp

theorem close (g h : Perm 6) (m : 4 ≤ meet g h) (eq : Equiv.Perm.sign g=Equiv.Perm.sign h) :
    (Pack52.moves g h).card ≤ 4 := by
  have a : 5 ≤ meet g h := by
    by_contra! no
    have f := parity g h
    rw [map_mul,map_inv,eq,inv_mul_cancel,show meet g h=4 by omega] at f
    exact (by decide : (1:ℤˣ)≠(-1:ℤˣ)^(7+4)) f
  have t := buys_bound g h
  have s : buys g h + (Pack52.moves g h).card=7 := by
    unfold buys Pack52.moves
    rw [filter_card_add_filter_neg_card_eq_card,card_univ,Fintype.card_fin]
  omega

theorem packing (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (near : ∀ i ∈ S,∀ j ∈ S,4 ≤ meet (σ i) (σ j)) :
    S.card ≤ 3*(d-1) := by
  let q (i) := Equiv.Perm.sign (σ i)=1
  have per (T : Finset I) (sub : T ⊆ S) (same : ∀ i ∈ T,∀ j ∈ T,Equiv.Perm.sign (σ i)=Equiv.Perm.sign (σ j)) :
      2*T.card ≤ 3*(d-1) :=
    Pack52.uniform edge T (fun i hi j hj => close _ _ (near i (sub hi) j (sub hj)) (same i hi j hj)) same
  have p := per (S.filter q) (filter_subset _ _) (fun i hi j hj =>
    Eq.trans (show Equiv.Perm.sign (σ i)=1 from (mem_filter.mp hi).2) (Eq.symm (mem_filter.mp hj).2))
  have z := per (S.filter fun i => ¬q i) (filter_subset _ _) (fun i hi j hj =>
    ((Int.units_eq_one_or _).resolve_left (mem_filter.mp hi).2).trans
      ((Int.units_eq_one_or _).resolve_left (mem_filter.mp hj).2).symm)
  have : (S.filter q).card + (S.filter fun i => ¬q i).card = S.card := filter_card_add_filter_neg_card_eq_card q
  omega
end Hept52

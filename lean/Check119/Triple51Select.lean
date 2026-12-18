import Check119.Triple51
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Triple51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B C H : Sub}
open Finset
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → P50.Perm 4}

theorem meets_pos (g h : P50.Perm 4) : 1 ≤ meet g h :=
    base_count.ge.trans (F51.mono (le_inf (base_L g) (base_L h)))

theorem meets_self (g : P50.Perm 4) : meet g g=5 := by unfold meet;rw [inf_idem];exact dimL _

theorem meets_symm (g h : P50.Perm 4) : meet g h=meet h g := by unfold meet;rw [inf_comm]

def buys (g h : P50.Perm 4) := (univ.filter (fun i => g i=h i)).card

theorem buys_bound (g h : P50.Perm 4) : 2*meet g h ≤ 5 + buys g h := by
  let p := g⁻¹*h
  have e : buys g h = (P50Perm.fixed p).card := by
    unfold buys P50Perm.fixed
    apply congrArg Finset.card
    ext x
    simp only [p,mem_filter,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq]
    rw [eq_comm (a:=g x)]
  have z : meet g h = p.cycleType.card + (P50Perm.fixed p).card := P50Perm.dim_five g h
  have a := P50Perm.fixed_size p
  have b := P50Perm.double_le p.cycleType fun _ t => Equiv.Perm.two_le_of_mem_cycleType t
  omega

theorem buys_total (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (g : P50.Perm 4) : ∑ i ∈ S, buys g (σ i) ≤ 5*(d-1) := by
  calc
    _ = ∑ i ∈ S, ∑ x, if σ i x=g x then 1 else 0 := by simp [buys,eq_comm]
    _ = ∑ x, (S.filter (fun i => σ i x=g x)).card := by rw [sum_comm];simp
    _ ≤ ∑ _x : Fin 5, (d-1) := sum_le_sum fun x _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (edge x _)
    _ = _ := by simp

theorem near (g h l : P50.Perm 4) (far : meet g h≤2)
    (low : buys g l+buys h l<4) :
    g≠h ∧ g≠l ∧ h≠l ∧ (meet g h=1 ∨ meet g l≤2 ∨ meet h l≤2) := by
  have gh : g≠h := fun t => by rw [t,meets_self] at far;omega
  have a := buys_bound g l
  have b := buys_bound h l
  have gl : g≠l := fun t => by rw [t,meets_self] at a;rw [t] at low;omega
  have hl : h≠l := fun t => by rw [t,meets_self] at b;rw [t] at low;omega
  refine ⟨gh,gl,hl,?_⟩
  by_contra! no
  have q := factor g h l
  have z := meets_pos g h
  rw [parity,parity,parity,show meet g h=2 by omega,show meet g l=3 by omega,
    show meet h l=3 by omega] at q
  exact (by decide : ¬(-1:ℤˣ)^(5+3)=(-1:ℤˣ)^(5+2)*(-1:ℤˣ)^(5+3)) q

theorem far_pair (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (big : 6*(d-1)<2*S.card+3) (pos : S.Nonempty) :
    ∃ i ∈ S,∃ j ∈ S,meet (σ i) (σ j) ≤ 2 := by
  by_contra! no
  let f := fun i : ↥S => σ i.val
  have cap (a b) : (univ.filter fun i => f i a=b).card ≤ d-1 := by
    apply le_trans _ (edge a b)
    apply card_le_card_of_injOn (fun i : ↥S => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact Subtype.val_injective.injOn
  have q (i j : ↥S) : 3 ≤ P50Perm.cycles ((f i)⁻¹*f j) := by
    rw [←P50Perm.dim_five];exact no _ i.property _ j.property
  obtain ⟨i,hi⟩ := pos
  have h := P50Perm.bound f cap q ⟨i,hi⟩
  rw [Fintype.card_coe] at h
  omega

theorem select (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (big : 6*(d-1)<2*S.card+3) (wide : 10*(d-1)<4*S.card) :
    ∃ i ∈ S,∃ j ∈ S,∃ k ∈ S, σ i≠σ k ∧ σ j≠σ k ∧
      (meet (σ i) (σ j)=1 ∨ (meet (σ i) (σ j)=2 ∧ meet (σ i) (σ k)=2)) := by
  obtain ⟨i,hi,j,hj,f⟩ := far_pair edge S big (card_pos.mp (by omega))
  obtain ⟨k,hk,small⟩ : ∃ k ∈ S,buys (σ i) (σ k)+buys (σ j) (σ k)<4 := by
    by_contra! no
    have z := sum_le_sum no
    rw [sum_add_distrib,sum_const,smul_eq_mul] at z
    have l := buys_total edge S (σ i)
    have r := buys_total edge S (σ j)
    omega
  obtain ⟨ij,ik,jk,t⟩ := near _ _ _ f small
  by_cases e : meet (σ i) (σ j)=1
  · exact ⟨i,hi,j,hj,k,hk,ik,jk,Or.inl e⟩
  have d2 : meet (σ i) (σ j)=2 := by have := meets_pos (σ i) (σ j);omega
  rcases t.resolve_left e with l|r
  · by_cases q : meet (σ i) (σ k)=1
    · exact ⟨i,hi,k,hk,j,hj,ij,jk.symm,Or.inl q⟩
    have := meets_pos (σ i) (σ k)
    exact ⟨i,hi,j,hj,k,hk,ik,jk,Or.inr ⟨d2,by omega⟩⟩
  by_cases q : meet (σ j) (σ k)=1
  · exact ⟨j,hj,k,hk,i,hi,ij.symm,ik.symm,Or.inl q⟩
  have := meets_pos (σ j) (σ k)
  exact ⟨j,hj,i,hi,k,hk,jk,ik,Or.inr ⟨(meets_symm _ _).trans d2,by omega⟩⟩

end
end Triple51
#print axioms Triple51.meets_pos
#print axioms Triple51.meets_self
#print axioms Triple51.meets_symm
#print axioms Triple51.buys_bound
#print axioms Triple51.buys_total
#print axioms Triple51.near
#print axioms Triple51.far_pair
#print axioms Triple51.select

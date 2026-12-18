import Check119.Spin51Three
set_option maxHeartbeats 1200000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}

open Finset
variable {I : Type} [Fintype I] {σ : I → P50.Perm 4}


theorem fixedEdge (g : P50.Perm 4) :
    (F51.one 0,F51.one (g 0)) ∈ L g := by
  apply (graph _ _).mpr
  intro j
  simp [F51.one,Pi.single_apply]

theorem meetEdge {g h : P50.Perm 4} (baseO : base ≤ O) (self : perp O=O) (size : count O=5)
    (a : count (plane O g)=3) (b : count (plane O h)=3) (shared : g 0 = h 0) :
    count (plane O g ⊔ plane O h) < 5 := by
  by_contra! big
  have e : plane O g ⊔ plane O h = O := eq_of_le_of_finrank_le
    (sup_le inf_le_left inf_le_left) (show count O ≤ count _ by omega)
  let x : Dom := (F51.one 0,F51.one (g 0))
  have u : x ∈ L g := fixedEdge g
  have v : x ∈ L h := by unfold x;rw [shared];exact fixedEdge h
  have m : x ∈ O := by
    apply self.le
    rw [←e,Small51.meet]
    exact ⟨anti inf_le_right ((perp_L g).ge u),anti inf_le_right ((perp_L h).ge v)⟩
  have t := plus (plane O g) (plane O h)
  rw [e] at t
  have q : base = plane O g ⊓ plane O h := eq_of_le_of_finrank_eq
    (le_inf (le_inf baseO (base_L g)) (le_inf baseO (base_L h)))
    (show count base=count _ by have : count base = 1 := base_dim;omega)
  have xb : x ∈ base := q.ge ⟨⟨m,u⟩,m,v⟩
  obtain ⟨c,p⟩ := mem_span_singleton.mp xb
  have f := congrArg (fun w : Dom => w.1 0) p
  have l := congrArg (fun w : Dom => w.1 1) p
  simp [x,F51.diag,F51.one] at f l
  exact zero_ne_one (l.symm.trans f)

theorem constant (σ : I → P50.Perm 4) (cap : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ 2)
    (S : Finset I) (n : 5 ≤ S.card) {x : Dom} (m : ∀ i ∈ S,x ∈ L (σ i)) : x ∈ base := by
  classical
  let T (j : Fin 5) := univ.filter (fun k => x.1 j=x.2 k)
  have large (j : Fin 5) : 3 ≤ (T j).card := by
    have maps (i) (hi : i ∈ S) : σ i j ∈ T j :=
      mem_filter.mpr ⟨mem_univ _,(graph _ _).mp (m i hi) j⟩
    have b := Q122Count.bins (g:=fun i => σ i j) maps 2 (fun k _ => le_trans
      (card_le_card (filter_subset_filter _ (subset_univ S))) (cap j k))
    omega
  have same (j : Fin 5) : x.1 j=x.1 0 := by
    by_contra ne
    have dis : Disjoint (T j) (T 0) := disjoint_left.mpr fun _ a b =>
      ne ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
    have q := card_le_univ (T j ∪ T 0)
    rw [card_union_of_disjoint dis,Fintype.card_fin] at q
    have := large j
    have := large 0
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  refine mem_span_singleton.mpr ⟨x.1 0,Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · simpa [F51.diag] using (same j).symm
  have e := (graph _ _).mp (m i hi) ((σ i).symm j)
  rw [Equiv.apply_symm_apply] at e
  simpa [F51.diag] using (same ((σ i).symm j)).symm.trans e

end
end Spin51
#print axioms Spin51.fixedEdge
#print axioms Spin51.meetEdge
#print axioms Spin51.constant

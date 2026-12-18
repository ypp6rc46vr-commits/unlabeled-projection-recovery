import Check119.Tri51Rows
namespace Tri51
open P50 F51 Iso51 Small51 Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
    {g h : Perm 4}

theorem other {X Y : Side 4 d} (n : ¬line X Y g ≤ line X Y h) :
    ¬ L g ≤ K X Y ⊔ L h := by
  intro le
  apply n
  rw [←imageL,←imageL]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp (le hx)
  rw [map_add,LinearMap.mem_ker.mp hu.1,zero_add]
  exact mem_map_of_mem hw

namespace Config
theorem edges (c : Config v X Y σ) {J : Type} [Fintype J] (f : J ↪ I)
    (a b) : (univ.filter fun j => σ (f j) a=b).card ≤ 2 := by
  have t := c.edge a b
  have u := c.hd
  apply le_trans _ (t.trans (show d-1≤2 by omega))
  apply card_le_card_of_injOn f
  · exact fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  exact f.injective.injOn

theorem axis_size (c : Config v X Y σ) (g : Perm 4) :
    (univ.filter fun i => line X Y g ≤ line X Y (σ i)).card ≤ 2 := by
  apply le_trans (axis_cap c g _ (fun i h => (mem_filter.mp h).2))
  have := c.hd;omega

theorem apart (c : Config v X Y σ) (g h : Perm 4) :
    ∃ f : Fin 3 ↪ I,∀ i, ¬line X Y g ≤ line X Y (σ (f i)) ∧ ¬line X Y h ≤ line X Y (σ (f i)) := by
  let S p := univ.filter fun i => line X Y p ≤ line X Y (σ i)
  let U := (S g ∪ S h)ᶜ
  have pos : 3 ≤ Fintype.card U := by
    rw [Fintype.card_coe,show U=(S g ∪ S h)ᶜ from rfl,card_compl,c.seven]
    have q := (card_union_le (S g) (S h)).trans (Nat.add_le_add (c.axis_size g) (c.axis_size h))
    omega
  let f : Fin 3 ↪ U := Function.Embedding.nonempty_of_card_le (by simpa using pos) |>.some
  refine ⟨f.trans (Function.Embedding.subtype _),fun i => ?_⟩
  have t := (f i).property
  simp only [U,S,mem_compl,mem_union,mem_filter,mem_univ,true_and,not_or] at t
  exact t

theorem pair_info (c : Config v X Y σ) (a : rank X Y g=1) (b : rank X Y h=1)
    (n : ¬line X Y g ≤ line X Y h) :
    count (L g ⊓ L h)=2 ∧ L g ⊓ L h ≤ K X Y := by
  have hi : count (L g ⊓ L h) ≤ 2 := (P50Perm.disjoint_five _ _
    (fun i e => n (P50Perm.common_le c.off a e))).1
  have w : dual X Y g ⊓ dual X Y h ≤ L g ⊓ L h := inf_le_inf inf_le_right inf_le_right
  have s := mono (show dual X Y g ⊔ dual X Y h ≤ K X Y from sup_le inf_le_left inf_le_left)
  have := c.six
  have := count_dual X Y g
  have := count_dual X Y h
  have := Low51.mm (dual X Y g) (dual X Y h)
  have := mono w
  have e := eq_of_le_of_finrank_eq w (show count (dual X Y g ⊓ dual X Y h)=count (L g ⊓ L h) by omega)
  exact ⟨by omega,e.ge.trans (inf_le_left.trans inf_le_left)⟩
end Config
end Tri51

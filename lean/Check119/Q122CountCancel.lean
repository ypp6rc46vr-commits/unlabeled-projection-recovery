import Check119.Q122CountBase
namespace Q122Count
open Finset Equiv Tri119
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Fin 4 → Fin d → ℝ} {σ : I → Perm (Fin 4)}

noncomputable def hits (X Y : Fin 4 → Fin d → ℝ) (τ : Perm (Fin 4)) :=
  univ.filter (fun a => X a = Y (τ a))

theorem noCommon (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (bad : ¬ ∃ τ : Perm (Fin 4), ∀ a, X a = Y (τ a)) :
    ∀ a b, X a ≠ Y b := by
  classical
  intro a b eq
  obtain ⟨τ,_,best⟩ := exists_max_image univ (fun t => (hits X Y t).card) univ_nonempty
  let S := hits X Y τ
  have pos : 0 < S.card := (card_pos.mpr (show (hits X Y (swap a b)).Nonempty from
    ⟨a,by simp [hits,eq]⟩)).trans_le (best _ (mem_univ _))
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ a, X a = Y (τ a) from fun z => bad ⟨τ,z⟩)
  have nj : j ∉ S := fun u => hj (mem_filter.mp u).2
  have z (i : I) := fixMatches (u:=fun a => proj v (X a) i) (z:=fun b => proj v (Y b) i)
    τ (σ i) S (fun a e => by dsimp only;rw [(mem_filter.mp e).2]) (h i)
  choose p fixed ok using z
  dsimp only at ok
  let T := (S.image τ)ᶜ
  have maps (i : I) (_ : i ∈ univ) : p i j ∈ T := by
    rw [show T = _ from rfl,mem_compl]
    intro e
    obtain ⟨x,hx,q⟩ := mem_image.mp e
    exact nj ((p i).injective ((fixed i x hx).trans q) ▸ hx)
  have small : T.card ≤ 3 := by
    simp only [T,card_compl,card_image_of_injective _ τ.injective,Fintype.card_fin]
    omega
  have ne (b : Fin 4) (hb : b ∈ T) : X j ≠ Y b := by
    intro he
    let t := swap (τ j) b * τ
    have sub : insert j S ⊆ hits X Y t := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hx with rfl|hs
      · simp [t,he]
      have f : τ x ≠ b := fun r => (mem_compl.mp hb) (mem_image.mpr ⟨x,hs,r⟩)
      have g : x ≠ j := by rintro rfl;contradiction
      simp only [t,Perm.mul_apply,swap_apply_of_ne_of_ne (τ.injective.ne g) f]
      exact (mem_filter.mp hs).2
    have big : (insert j S).card ≤ S.card := (card_le_card sub).trans (best t (mem_univ _))
    rw [card_insert_of_notMem nj] at big
    omega
  have q := bins (g:=fun i => p i j) maps (d-1) (fun y hy =>
    le_trans (card_le_card (fun i e => mem_filter.mpr ⟨mem_univ _,by have a : p i j = y := (mem_filter.mp e).2;rw [ok i j,a]⟩))
      (capacity hd sp _ _ (ne y hy)))
  rw [card_univ,m] at q
  have le := q.trans (Nat.mul_le_mul_right _ small)
  omega
end Q122Count
#print axioms Q122Count.noCommon

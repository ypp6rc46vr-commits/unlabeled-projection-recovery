import Check119.StocInputShift
open Finset Function OAUniform119 StocSize119 StocBlock119
namespace StocInput119
variable {m k t v : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem input_blocks (M : Matrix (Fin k) (Fin m × Fin v) K) (T : Finset (Fin m))
    (h : (M.submatrix id (pickCols v T)).rank = Fintype.card (↥T × Fin v)) :
    UniformOn T (fun (u : Fin k → K) i j => encode M u (i,j)) := by
  intro a b
  let A := M.submatrix id (pickCols v T)
  obtain ⟨w,uw⟩ := encode_surj A h (fun x => b x.1 x.2 - a x.1 x.2)
  let f := fun (u : Fin k → K) (i : ↥T) j => encode M u (i.val,j)
  apply card_equiv (Equiv.addRight w)
  intro u
  simp only [mem_filter,mem_univ,true_and]
  change f u = a ↔ f (u+w) = b
  have eq : f (u+w) = f u + (b-a) := by
    funext i j
    dsimp [f]
    rw [encode_add]
    exact congrArg (encode M u (i.val,j) + ·) (congrFun uw (i,j))
  rw [eq]
  constructor
  · intro e
    rw [e,add_sub_cancel]
  · intro e
    exact add_right_cancel (e.trans (add_sub_cancel a b).symm)

theorem binary (m t v : ℕ) :
    ∃ x : (Fin (v*t + extra m t 2) → ZMod 2) → Fin m → ZMod (2^v),
      ∀ T : Finset (Fin m),T.card = t → UniformOn T x := by
  let e := (ZMod.finEquiv 2).symm.toEquiv.trans (finCongr (ZMod.card 2).symm)
  let f := Fintype.equivOfCardEq
    (show Fintype.card (Fin v → ZMod 2) = Fintype.card (ZMod (2^v)) by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,ZMod.card])
  have g : ∃ x : (Fin (v*t + extra m t (Fintype.card (ZMod 2))) → ZMod 2) →
      Fin m → ZMod (2^v), ∀ T : Finset (Fin m),T.card = t → UniformOn T x := by
    let M := selected e m t v
    let x := fun u i j => encode M u (i,j)
    refine ⟨fun u i => f (x u i),?_⟩
    intro T hT a b
    rw [relabel T x (fun _ => f) a,relabel T x (fun _ => f) b]
    exact input_blocks _ T (success e m t v T hT) _ _
  rwa [ZMod.card] at g

theorem initial_list (m n t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (c : Channel (ZMod (2 ^ StocSize119.L m n t)) n) (bal : Balanced c)
    (small : (univ.filter fun q => c.a q ≠ c.b q).card ≤ 4*n) :
    ∃ Y : Fin (StocSize119.initial m n t) → Fin m → Fin n, Strength t Y := by
  obtain ⟨x,hx⟩ := binary m t (L m n t)
  have h : Fintype.card (Fin (L m n t*t + extra m t 2) → ZMod 2) = 2^bits m n t := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,extra,bits,add_assoc]
  obtain ⟨z,hu,hc⟩ := shifted ht hm hn (ZMod.card _) h x hx c small
  obtain ⟨Y,hY⟩ := lift _ hu c bal (by omega) (min_le_left _ _) hc
  apply number Y hY
  rw [Fintype.card_prod,Fintype.card_fin,h]
  rfl

end StocInput119
#print axioms StocInput119.input_blocks
#print axioms StocInput119.binary
#print axioms StocInput119.initial_list
#check StocInput119.initial_list

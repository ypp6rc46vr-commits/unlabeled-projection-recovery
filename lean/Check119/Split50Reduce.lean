import Check119.Split50Rep
namespace Flag50
open Tri119 P50 Finset Q122Count
open scoped Classical
variable {s d n : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ}

theorem descend (hd : 2 ≤ d) (hn : 2 ≤ n) (alg : AlgebraicIndependent ℚ v)
    (many : cutoff d n < Fintype.card I) (bad : ¬ Recover n v) :
    ∃ (k : ℕ) (W : Finset I), n=2*k ∧ Fintype.card I ≤ Fintype.card W+(d-1) ∧
      ∃ w : W × Fin d → ℝ, AlgebraicIndependent ℚ w ∧ ¬ Recover k w := by
  have big : d ≤ Fintype.card I := by exact_mod_cast ((large hn d).1.trans many.le)
  obtain ⟨s,le,⟨a⟩⟩ := prepare alg big bad
  obtain ⟨eq,g,H,h⟩ := a.rigid hn alg le many
  obtain ⟨q,u,nz,move⟩ := Bad.blocks_all h
  obtain ⟨R,qr,rep⟩ := a.representative q u nz move
  let W := univ.filter fun i => proj v u i ≠ 0
  have cnt : Fintype.card I ≤ Fintype.card W + (d-1) := by
    have t := capacity hd (spark_of_independent v alg) u 0 nz
    have e : Wᶜ = univ.filter (fun i => proj v u i = proj v (0 : Vec d) i) := by
      ext i;simp [W,proj]
    rw [←e,card_compl] at t
    rw [Fintype.card_coe];omega
  have ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let w : W × Fin d → ℝ := v ∘ (fun z => (z.1.val,z.2))
  have alg' : AlgebraicIndependent ℚ w := by
    apply alg.comp
    exact fun x y t => Prod.ext (Subtype.ext (congrArg Prod.fst t)) (congrArg (fun z : I × Fin d => z.2) t)
  let A := {j // R j ∧ Bad.left j}
  let B := {j // R j ∧ ¬Bad.left j}
  have row (i : W) : ∃ e : A ≃ B,∀ j,proj w (a.points j.val) i = proj w (a.points (e j).val) i :=
    rep i (mem_filter.mp i.property).2
  obtain ⟨i⟩ := ne
  obtain ⟨e,_⟩ := row i
  have sz : Fintype.card A + Fintype.card B = n := (Bad.halves Bad.left R (a.flip q) qr).trans eq
  have same := Fintype.card_congr e
  let k := Fintype.card A
  have two : n=2*k := by unfold k;omega
  let l := (Fintype.equivFin A).symm
  let r := (Fintype.equivFinOfCardEq same.symm).symm
  refine ⟨k,W,two,cnt,w,alg',fun ok => ?_⟩
  let X := fun j => a.points (l j).val
  let Y := fun j => a.points (r j).val
  have mt : Match w X Y := by
    intro i
    obtain ⟨p,hp⟩ := row i
    refine ⟨(l.trans p).trans r.symm,fun j => ?_⟩
    simpa only [X,Y,Equiv.trans_apply,Equiv.apply_symm_apply] using hp (l j)
  obtain ⟨z,hz⟩ := ok X Y mt
  let j : Fin k := ⟨0,by omega⟩
  have t : (l j).val = (r (z j)).val := h.inj (hz j)
  exact (r (z j)).property.2 (t ▸ (l j).property.2)

theorem single (alg : AlgebraicIndependent ℚ v) (many : d ≤ Fintype.card I) : Recover 1 v := by
  intro X Y eq
  refine ⟨Equiv.refl _,fun j => ?_⟩
  apply separate (spark_of_independent v alg) univ (by rw [card_univ];exact many)
  intro i _
  obtain ⟨p,h⟩ := eq i
  simpa only [Subsingleton.elim (p j) j] using h j
end Flag50

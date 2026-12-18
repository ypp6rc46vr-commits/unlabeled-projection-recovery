import Check119.Hex52Base
import Check119.Split50Rep
import Check119.Three52Upper
namespace Hex52.Case
open P50 Flag50 Flag50.Bad Finset Tri119 Q122Count
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}

theorem agree (c : Case v X Y σ) (i : I) (a) :
    proj v (X a) i = proj v (Y (σ i a)) i := by
  apply sub_eq_zero.mp
  change (fun k => v (i,k)) ⬝ᵥ X a - (fun k => v (i,k)) ⬝ᵥ Y (σ i a)=0
  rw [←dotProduct_sub,dotProduct_comm]
  exact c.z i a

set_option maxHeartbeats 1000000
theorem unsplit (c : Case v X Y σ) (g : Perm 5) :
    ¬ ∃ u : Vec d, u ≠ 0 ∧ ∀ a, diff X Y g a = u ∨ diff X Y g a = -u := by
  rintro ⟨u,nz,step⟩
  have hd : 2 ≤ d := by have := c.hd;omega
  have big : d ≤ Fintype.card I := by have := c.m;omega
  have alg := c.alg
  let a : Bad v 5 := ⟨X,Y,σ,c.cx,c.cy,c.off,c.agree⟩
  have inj : Function.Injective a.points := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (c.ix e)
    · exact (c.off i j e).elim
    · exact (c.off j i e.symm).elim
    exact congrArg Sum.inr (c.iy e)
  let q := (Equiv.sumCongr g g.symm).trans (Equiv.sumComm _ _)
  have inv (j : J 5) : q (q j)=j := by cases j <;> simp [q]
  have sw (j : J 5) : left (q j) ↔ ¬left j := by cases j <;> simp [q,left]
  have move (j : J 5) : a.points (q j)-a.points j=u ∨ a.points (q j)-a.points j= -u := by
    cases j with
    | inl x =>
      change Y (g x)-X x=u ∨ Y (g x)-X x= -u
      rw [←neg_sub]
      rcases step x with h|h <;> unfold P50.diff at h <;> simp [h]
    | inr y =>
      obtain ⟨x,rfl⟩ := g.surjective y
      change X (g.symm (g x))-Y (g x)=u ∨ X (g.symm (g x))-Y (g x)= -u
      rw [Equiv.symm_apply_apply]
      exact step x
  let R (j : J 5) := a.points (q j) - a.points j = u
  have nu : -u≠u := by
    intro eq
    apply nz
    ext j
    have l := congrFun eq j
    simp only [Pi.neg_apply,Pi.zero_apply] at *
    linarith
  have qr (j) : R (q j) ↔ ¬R j := by
    unfold R
    rw [inv,←neg_sub (a.points (q j)) (a.points j)]
    rcases move j with h|h <;> simp [h,nu]
  have rep (i) (nt : proj v u i ≠ 0) : ∃ e : {j // R j ∧ left j} ≃ {j // R j ∧ ¬left j},
        ∀ j,proj v (a.points j.val) i = proj v (a.points (e j).val) i := by
    refine Shift50.representatives left R (q) (a.flip i) (fun j => proj v (a.points j) i)
      (inv) qr (sw) ?_ (a.same i) (a.swap i) nt
    intro j t
    have h : a.points (q j) = a.points j + u := (sub_eq_iff_eq_add'.mp t)
    simp only [h,proj,Pi.add_apply,smul_add,sum_add_distrib]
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
  letI : DecidablePred R := fun j => Classical.propDecidable (R j)
  let A := {j // R j ∧ Bad.left j}
  let B := {j // R j ∧ ¬Bad.left j}
  have row (i : W) : ∃ e : A ≃ B,∀ j,proj w (a.points j.val) i = proj w (a.points (e j).val) i :=
    rep i (mem_filter.mp i.property).2
  obtain ⟨i⟩ := ne
  obtain ⟨e,_⟩ := row i
  have sz : Fintype.card A + Fintype.card B = 6 := Bad.halves Bad.left R q qr
  have same := Fintype.card_congr e
  let k := Fintype.card A
  have two : 6=2*k := by unfold k;omega
  let l := (Fintype.equivFin A).symm
  let r := (Fintype.equivFinOfCardEq same.symm).symm
  have ok : Recover k w := by
    rw [show k=3 by omega]
    exact Three52.three (by have := c.m;omega) alg' 
  let X := fun j => a.points (l j).val
  let Y := fun j => a.points (r j).val
  have mt : Match w X Y := by
    intro i
    obtain ⟨p,hp⟩ := row i
    refine ⟨(l.trans p).trans r.symm,fun j => ?_⟩
    simpa only [X,Y,Equiv.trans_apply,Equiv.apply_symm_apply] using hp (l j)
  obtain ⟨z,hz⟩ := ok X Y mt
  let j : Fin k := ⟨0,by omega⟩
  have t : (l j).val = (r (z j)).val := inj (hz j)
  exact (r (z j)).property.2 (t ▸ (l j).property.2)

end Hex52.Case

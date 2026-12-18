import Check119.Hex52Main
import Check119.Hept52Far
namespace Hept52
open P50 Flag50 Finset Tri119 Q122Count
variable {d : ℕ}
theorem setup (v : Fin (3*d+3) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : 17 ≤ d) (bad : ¬Recover 7 v) :
    ∃ X Y σ, Case v X Y σ := by
  have m := Fintype.card_fin (3*d+3)
  obtain ⟨s,le,⟨b⟩⟩ := prepare alg (by omega) bad
  have n : s=6 := by
    by_contra ne
    let e := Fin.castLEEmb (show 3*d-1 ≤ 3*d+3 by omega)
    let w := v ∘ (fun x : Fin (3*d-1) × Fin d => (e x.1,x.2))
    have aw : AlgebraicIndependent ℚ w := alg.comp _ (fun x y h =>
      Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun t : Fin (3*d+3) × Fin d => t.2) h))
    have ok : Recover 6 w := Hex52.uniform (by omega) w aw
    obtain ⟨p,hp⟩ := Hex52.shrink (show s+1 ≤ 6 by omega) ok b.X b.Y
      (fun i => ⟨b.σ (e i),b.agree (e i)⟩)
    exact b.off 0 _ (hp 0)
  subst s
  have sp := spark_of_independent v alg
  have t : 2 ≤ d := by omega
  refine ⟨b.X,b.Y,b.σ,alg,hd,m,b.cx,b.cy,b.off,?_,?_⟩
  · intro i a
    change (b.X a-b.Y (b.σ i a)) ⬝ᵥ (fun k => v (i,k))=0
    rw [dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (b.agree i a)
  intro x y
  apply le_trans _ (capacity t sp _ _ (b.off x y))
  exact card_le_card (fun i z => mem_filter.mpr ⟨mem_univ _,by rw [b.agree i x,(mem_filter.mp z).2]⟩)
end Hept52

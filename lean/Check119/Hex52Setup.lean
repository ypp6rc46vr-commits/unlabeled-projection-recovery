import Check119.Hex52Split
import Check119.Tri51Main
import Check119.Pow50
namespace Hex52
open P50 Flag50
open Finset Tri119 Q122Count Module
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Side 5 d} {σ : I → Perm 5}
theorem simple (hd : 2 ≤ d) (m : Fintype.card I = 3*d-1) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (off : ∀ a b, X a ≠ Y b) : Function.Injective X := by
  classical
  intro a b e
  by_contra ne
  let S := fun j k => univ.filter (fun i => σ i j = k)
  have q (k) : (S a k).card + (S b k).card ≤ d-1 := by
    have dis : Disjoint (S a k) (S b k) := disjoint_left.mpr fun i x y =>
      ne ((σ i).injective ((mem_filter.mp x).2.trans (mem_filter.mp y).2.symm))
    rw [← card_union_of_disjoint dis]
    apply le_trans _ (capacity hd sp _ _ (off a k))
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with z|z
    · rw [h i a,(mem_filter.mp z).2]
    rw [e,h i b,(mem_filter.mp z).2]
  have t (j) : ∑ k, (S j k).card = 3*d-1 := by
    unfold S
    rw [← card_eq_sum_card_fiberwise (s:=univ) (f:=fun i => σ i j) (t:=univ) (fun i _ => mem_univ _),card_univ,m]
  have r := sum_le_sum (s:=univ) (fun k _ => q k)
  rw [sum_add_distrib,t,t,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at r
  omega

omit [Fintype I] in
theorem shrink {n m : ℕ} (le : m ≤ n) (ok : Recover n v) : Recover m v := by
  induction le with
  | refl => exact ok
  | step _ ih => exact ih (Pow50.step ok)

theorem setup (v : Fin (3*d-1) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : 10 ≤ d) (bad : ¬Recover 6 v) :
    ∃ X Y σ, Case v X Y σ := by
  have m := Fintype.card_fin (3*d-1)
  obtain ⟨s,le,⟨b⟩⟩ := prepare alg (by omega) bad
  have n : s=5 := by
    by_contra ne
    let e := Fin.castLEEmb (show 3*d-2 ≤ 3*d-1 by omega)
    let w := v ∘ (fun x : Fin (3*d-2) × Fin d => (e x.1,x.2))
    have aw : AlgebraicIndependent ℚ w := alg.comp _ (fun x y h =>
      Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun t : Fin (3*d-1) × Fin d => t.2) h))
    have ok : Recover 5 w := Tri51.uniform (by omega) w aw
    obtain ⟨p,hp⟩ := shrink (show s+1 ≤ 5 by omega) ok b.X b.Y
      (fun i => ⟨b.σ (e i),b.agree (e i)⟩)
    exact b.off 0 _ (hp 0)
  subst s
  have sp := spark_of_independent v alg
  have t : 2 ≤ d := by omega
  have ix := simple t m sp b.agree b.off
  have iy := simple (X:=b.Y) (Y:=b.X) (σ:=fun i => (b.σ i).symm) t m sp
    (fun i a => by simpa using (b.agree i ((b.σ i).symm a)).symm) (fun a y => (b.off y a).symm)
  refine ⟨b.X,b.Y,b.σ,alg,hd,m,b.cx,b.cy,b.off,ix,iy,?_,?_⟩
  · intro i a
    change (b.X a-b.Y (b.σ i a)) ⬝ᵥ (fun k => v (i,k))=0
    rw [dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (b.agree i a)
  intro x y
  apply le_trans _ (capacity t sp _ _ (b.off x y))
  exact card_le_card (fun i z => mem_filter.mpr ⟨mem_univ _,by rw [b.agree i x,(mem_filter.mp z).2]⟩)
end Hex52

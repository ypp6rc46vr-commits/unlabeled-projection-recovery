import Check119.Cyclic122Square
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset Matrix
open scoped Classical
variable {a n v : V}
theorem exists_partner (h : a ≠ 0) : ∃ u,gram a u=1 := by
  obtain ⟨x,hx⟩ : ∃ x,gram a x ≠ 0 := by_contra fun z =>
    h (nondeg a (fun t => by_contra fun e => z ⟨t,e⟩))
  exact ⟨(gram a x)⁻¹ • x,by rw [smul_r,inv_mul_cancel₀ hx]⟩

section
variable {R : Type} [CommRing R]
set_option maxRecDepth 5000 in
theorem det_six3 {z : Fin 4 → Six R} {a u : Six R} (e : ∀ i,gram a (z i)=0)
    (q : gram a a=0) (g : gram a u=1) : ∃ t : R, -(gmat z z).det= -(t^2) := by
  have h := det_six (prepend a (prepend u z))
  have w := (det_two (r:=4) (v:=z) a u e q).symm.trans h
  rw [g,one_pow,neg_mul,one_mul] at w
  exact ⟨_,w⟩

theorem cross_sq {a n v b u w : Six R}
    (aa : gram a a=0) (ab : gram a b=0) (av : gram a v=0) (an : gram a n=0)
    (bb : gram b b=0) (bv : gram b v=0) (bn : gram b n=0) (vn : gram v n=0)
    (au : gram a u=1) (aw : gram a w=0) (bw : gram b w=1) :
    ∃ t : R,gram n n * gram v v= -(t^2) := by
  let p : Fin 2 → Six R := ![n,v]
  have e (i) : gram b (p i)=0 := by fin_cases i <;> simp [p,bv,bn]
  have s : (gmat p p).det=gram n n * gram v v := by
    simp [det_fin_two,p,vn]
  have left (i) : gram a (prepend b (prepend w p) i)=0 := by
    cases i using Fin.cases with
    | zero => exact ab
    | succ j => cases j using Fin.cases with
      | zero => exact aw
      | succ k =>
        fin_cases k
        · exact an
        · exact av
  obtain ⟨t,h⟩ := det_six3 (z:=prepend b (prepend w p)) left aa au
  rw [det_two (v:=p) b w e bb,bw,s,one_pow,neg_mul,one_mul,neg_neg] at h
  exact ⟨t,h⟩
end
theorem second_square {W : Submodule FF V} (ha : a ∈ W)
    (pa : a ∈ form.orthogonal W) (pn : n ∈ form.orthogonal W)
    (nz : a ≠ 0) (bad : W ⊓ form.orthogonal W ≠ span FF {a}) (hv : v ∈ W) :
    ∃ t : FF,gram n n * gram v v= -(t^2) := by
  obtain ⟨e,⟨em,ep⟩,ew⟩ := Set.not_subset.mp
    (show ¬(↑(W ⊓ form.orthogonal W : Submodule FF V) : Set V) ⊆ ↑(span FF {a}) from
      fun h => bad (le_antisymm h ((span_singleton_le_iff_mem _ _).mpr ⟨ha,pa⟩)))
  obtain ⟨u,g⟩ := exists_partner nz
  let b := e+(-gram e u) • a
  have bm : b ∈ W := W.add_mem em (W.smul_mem _ ha)
  have bp : b ∈ form.orthogonal W := add_mem ep (smul_mem _ _ pa)
  have bn : b ≠ 0 := by
    intro z
    change e+_ = 0 at z
    exact ew (mem_span_singleton.mpr ⟨gram e u,by simpa using (eq_neg_of_add_eq_zero_left z).symm⟩)
  obtain ⟨y,hy⟩ := exists_partner bn
  let w := y+(-gram a y) • u
  have aw : gram a w=0 := by unfold w;rw [add_r,smul_r,g];ring
  have bu : gram b u=0 := by unfold b;rw [add_l,smul_l,g];ring
  have bw : gram b w=1 := by unfold w;rw [add_r,smul_r,bu,hy];ring
  exact cross_sq (pa a ha) (bp a ha) ((sym a v).trans (pa v hv)) (pn a ha)
    (bp b bm) ((sym b v).trans (bp v hv)) (pn b bm) (pn v hv) g aw bw

theorem integral_square {p : Pol} {x : FF} (h : algebraMap Pol FF p = -(x^2)) :
    ∃ q : Pol,p= -(q^2) := by
  have t : IsIntegral Pol (x^2) := by
    rw [show x^2=algebraMap Pol FF (-p) by rw [map_neg,h,neg_neg]]
    exact isIntegral_algebraMap
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) t
  exact ⟨q,IsFractionRing.injective Pol FF (by rw [map_neg,map_pow,hq,h])⟩
end Cyclic122
#print axioms Cyclic122.cross_sq
#print axioms Cyclic122.second_square
#print axioms Cyclic122.integral_square

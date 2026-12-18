import Check119.Cyclic122Border
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset Matrix
open scoped Classical
variable {R : Type} [CommRing R] {r : ℕ}
abbrev prepend (x : Six R) (v : Fin r → Six R) :=
  Fin.cons (α:=fun _ => Six R) x v
theorem null_iff [IsDomain R] (v w : Fin r → Six R) :
    (gmat v w).det=0 ↔ ∃ c : Fin r → R,c ≠ 0 ∧ ∀ i,gram (v i) (∑ j,c j • w j)=0 := by
  have t (c : Fin r → R) (i) :
      ((gmat v w) *ᵥ c) i = gram (v i) (∑ j,c j • w j) := by
    simp [Matrix.mulVec,dotProduct,gram,mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,mul_comm,mul_left_comm]
  rw [←exists_mulVec_eq_zero_iff]
  simp only [funext_iff (f:=_ *ᵥ _),t,Pi.zero_apply]

theorem border_zero [IsDomain R] {a x : Six R} {v : Fin r → Six R}
    (n : a ≠ 0) (h : a ∈ span R (Set.range v)) (s : ∀ i,gram (v i) a = 0)
    (e : gram a x=0) (y : Six R) : border v x y=0 := by
  obtain ⟨c,k⟩ := (mem_span_range_iff_exists_fun R).mp h
  let d : Fin (r+1) → R := Fin.cons 0 c
  have b : ∑ i,d i • prepend y v i=a := by simpa [Fin.sum_univ_succ,prepend,d]
  apply (null_iff _ _).mpr
  refine ⟨d,fun t => n (by rw [←b,t];simp),fun i => ?_⟩
  change gram (prepend x v i) (∑ j,d j • prepend y v j)=0
  rw [b]
  cases i using Fin.cases
  · exact (sym x a).trans e
  · exact s _

theorem border_factor [IsDomain R] {a u : Six R} {v : Fin r → Six R}
    (n : a ≠ 0) (h : a ∈ span R (Set.range v)) (s : ∀ i,gram (v i) a = 0)
    (t : gram a u=1) (x : Six R) :
    border v x x=border v u u * gram a x ^2 := by
  have l (y) : border v x y=gram a x*border v u y := by
    let c := -(gram a x)
    have eq := border_zero n h s (x:=x+c • u) (by rw [add_r,smul_r,t];unfold c;ring) y
    rw [border_add,border_scale] at eq
    unfold c at eq;linear_combination eq
  rw [l,border_sym v u,l];ring

theorem perp_of_gen {x : V} {v : Fin r → V} (h : ∀ i,gram (v i) x=0) :
    x ∈ form.orthogonal (span FF (Set.range v)) := by
  intro y hy
  change form y x = 0
  induction hy using Submodule.span_induction with
  | mem y a => obtain ⟨i,rfl⟩ := a;exact h i
  | zero => simp
  | add b c _ _ p q => rw [map_add,LinearMap.add_apply,p,q,add_zero]
  | smul t b _ p => rw [map_smul,LinearMap.smul_apply,p,smul_zero]

theorem border_rank {a u : V} {v : Fin r → V}
    (h : a ∈ span FF (Set.range v)) (s : ∀ i,gram (v i) a = 0)
    (t : gram a u=1) (li : LinearIndependent FF v)
    (rad : span FF (Set.range v) ⊓ form.orthogonal (span FF (Set.range v)) = span FF {a}) :
    border v u u ≠ 0 := by
  intro e
  obtain ⟨c,k,z⟩ := (null_iff (prepend u v) (prepend u v)).mp e
  let W := span FF (Set.range v)
  let y := ∑ i,c i.succ • v i
  have mem : y ∈ W := W.sum_mem (fun i _ => W.smul_mem _ (subset_span (Set.mem_range_self i)))
  have eval : ∑ i,c i • prepend u v i=c 0 • u+y := by simp [Fin.sum_univ_succ,prepend,y]
  rw [eval] at z
  have perp : c 0 • u+y ∈ form.orthogonal W :=
    perp_of_gen (fun i => z i.succ)
  have p : gram a (c 0 • u+y)=0 := perp _ h
  have o : gram a y=0 := (sym a y).trans (perp_of_gen s y mem)
  rw [add_r,smul_r,t,o,mul_one,add_zero] at p
  rw [p,zero_smul,zero_add] at perp z
  obtain ⟨b,bv⟩ := mem_span_singleton.mp (show y ∈ span FF {a} from rad ▸
    (show y ∈ W ⊓ form.orthogonal W from ⟨mem,perp⟩))
  have m : gram u y=0 := z 0
  rw [←bv,smul_r,sym u a,t,mul_one] at m
  rw [m,zero_smul] at bv
  apply k
  funext i
  cases i using Fin.cases
  · exact p
  exact Fintype.linearIndependent_iff.mp li (fun i => c i.succ) bv.symm _
end Cyclic122
#print axioms Cyclic122.null_iff
#print axioms Cyclic122.border_zero
#print axioms Cyclic122.border_factor
#print axioms Cyclic122.border_rank

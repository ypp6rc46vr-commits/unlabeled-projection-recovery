import Check119.Cyclic122Normal
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule M122Jac
open scoped Classical
variable {a : Six Pol} {A : Family} {G : Finset ℝ} {d : ℕ}
def vary (a : Six Pol) (A : Family) : A →ₗ[ℝ] Six Pol where
  toFun b := motion a b.val
  map_add' b c := by ext i j;simp [motion]
  map_smul' t b := by ext i j;simp [motion]

theorem lower_rank (nz : quart a ≠ 0) (f : Free A G) (z : ∀ x ∈ G,eval x (quart a)=0)
    (L : Submodule ℝ (Six Pol)) [FiniteDimensional ℝ L]
    (ha : a ∈ L) (hb : ∀ b : A,motion a b.val ∈ L) :
    G.card+1 ≤ finrank ℝ L := by
  let v : L := ⟨a,ha⟩
  have n : v ≠ 0 := by
    intro e
    have h : a = 0 := congrArg Subtype.val e
    exact nz (by simp [h,quart,gram,normal])
  let U := span ℝ {v}
  let V := (vary a A).codRestrict L hb
  have surj : Function.Surjective (report A G) := by
    intro g
    obtain ⟨b,hb⟩ := f (fun x => if h : x ∈ G then g ⟨x,h⟩ else 0)
    exact ⟨b,funext fun x => (hb x x.property).trans (dif_pos x.property)⟩
  have kill (b : A) (eq : (U.mkQ.comp V) b=0) : report A G b=0 := by
    obtain ⟨t,w⟩ := mem_span_singleton.mp (show V b ∈ U from Quotient.mk_eq_zero _ |>.mp eq)
    exact funext fun x => kills nz (z x.val x.property) t (congrArg Subtype.val w.symm)
  have h := Slope50.bound _ _ surj kill
  rw [finrank_pi,Fintype.card_coe] at h
  have e := U.finrank_quotient_add_finrank
  rw [show finrank ℝ U=1 from finrank_span_singleton n] at e
  exact (Nat.add_le_add_right h 1).trans_eq e

theorem degrees (nz : quart a ≠ 0) (f : Free A G) (z : ∀ x ∈ G,eval x (quart a)=0)
    (da : Bound a d) (M : Submodule Pol (Six Pol))
    (ha : a ∈ M) (hb : ∀ b : A,motion a b.val ∈ M) :
    ∃ (r : ℕ) (c : Fin r → Col (Fin 6)),(∀ j,c j ∈ pool M d) ∧
      LinearIndependent FF (fun j => castV (c j).2) ∧
      a ∈ box c d ∧ G.card+1 + ∑ j,(c j).1 ≤ r*(d+1) := by
  obtain ⟨r,c,b,li,s,t⟩ := columns M d
  have aL := s a ha da
  have h := lower_rank nz f z _ aL (fun j => s _ (hb j)
    (fun i => (ddegree j.val _).trans (da i)))
  exact ⟨r,c,b,li,aL,(Nat.add_le_add_right h _).trans t⟩

theorem inside {J : Type} {c : J → Col (Fin 6)} (h : a ∈ box c d) :
    a ∈ span Pol (Set.range (fun j => (c j).2)) := by
  let L := span Pol (Set.range (fun j => (c j).2))
  suffices box c d ≤ L.restrictScalars ℝ from this h
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact L.smul_mem _ (subset_span (Set.mem_range_self j.1))
end Cyclic122
#print axioms Cyclic122.lower_rank
#print axioms Cyclic122.degrees
#print axioms Cyclic122.inside

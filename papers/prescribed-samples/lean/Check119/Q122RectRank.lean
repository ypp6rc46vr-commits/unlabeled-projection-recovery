import Check119.Q122RectForm
namespace Rect122
noncomputable section
open Cube122 Module Equiv
variable {d : ℕ} {X Y : S → Space d} {s t : Perm S}

theorem Form.zero (p : Form X Y s t) (f : Space d →ₗ[ℝ] ℝ)
    (a : f p.A=0) (b : f p.B=0) (c : f p.C=0) :
    (∀ i,f (X i)=0) ∧ (∀ j,f (Y j)=0) := by
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := p.p.surjective i
    rw [p.xs]
    fin_cases j <;> simp [a,b,c]
  intro j
  obtain ⟨k,rfl⟩ := s.surjective j
  obtain ⟨i,rfl⟩ := p.p.surjective k
  rw [p.ys]
  fin_cases i <;> simp [a,b,c]

theorem Form.dim (p : Form X Y s t) :
    finrank ℝ (LinearMap.range (pairMap X Y)) ≤
      finrank ℝ (LinearMap.range (axesMap (pairing d) p.A p.B p.C)) := by
  let G := axesMap (pairing d) p.A p.B p.C
  have sub : LinearMap.ker G ≤ LinearMap.ker (pairMap X Y) := by
    intro z hz
    change G z=0 at hz
    have t := p.zero (pairing d z) (congrFun hz 0) (congrFun hz 1) (congrFun hz 2)
    exact Prod.ext (funext t.1) (funext t.2)
  have e := Submodule.finrank_mono sub
  have l := LinearMap.finrank_range_add_finrank_ker G
  have m := LinearMap.finrank_range_add_finrank_ker (pairMap X Y)
  change _ ≤ finrank ℝ (LinearMap.range G)
  linarith! only [e,l,m]

theorem rank_le (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) (ht : finrank ℝ (line X Y t)=1)
    (st : line X Y s≠line X Y t) :
    finrank ℝ (LinearMap.range (pairMap X Y)) ≤ 3 := by
  by_contra! e
  obtain ⟨p⟩ := form e.le cx off hs ht st
  exact e.not_ge (p.dim.trans (by simpa using Submodule.finrank_le (LinearMap.range (axesMap (pairing d) p.A p.B p.C))))

theorem Form.surj (p : Form X Y s t) (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y))) :
    Function.Surjective (axesMap (pairing d) p.A p.B p.C) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  simpa using rk.trans p.dim

theorem Form.product (p : Form X Y s t) (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (sq : ∀ w : Space d,(∑ a,(pairing d w (X a))^2) = ∑ a,(pairing d w (Y a))^2) :
    p.u*p.v= -1 := by
  obtain ⟨z,q⟩ := p.surj rk ![1,1,0]
  have a : pairing d z p.A=1 := congrFun q 0
  have b : pairing d z p.B=1 := congrFun q 1
  have c : pairing d z p.C=0 := congrFun q 2
  have h : (∑ j,(pairing d z (X (p.p j)))^2)=∑ j,(pairing d z (Y (s (p.p j))))^2 := by
    exact (Equiv.sum_comp p.p (fun j => (pairing d z (X j))^2)).trans
      ((sq z).trans (Equiv.sum_comp (p.p.trans s) (fun j => (pairing d z (Y j))^2)).symm)
  simp_rw [p.xs,p.ys] at h
  simp [S,Fin.sum_univ_succ,a,b,c] at h
  linarith only [h]
end
end Rect122
#print axioms Rect122.rank_le
#print axioms Rect122.Form.surj
#print axioms Rect122.Form.product

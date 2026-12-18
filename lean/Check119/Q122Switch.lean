import Check119.Q122Main
namespace Q122
open Cube122 Equiv Tri119 Module Finset
noncomputable section
variable {d : ℕ}
def evenSet (u v w : Space d) : S → Space d := ![0,u+v,u+w,v+w]
def oddSet (u v w : Space d) : S → Space d := ![u,v,w,u+v+w]

theorem parity (u v w : Space d) (a : u ≠ 0) (b : v ≠ 0) (c : w ≠ 0) :
    ¬ ∃ p : Perm S, ∀ j, evenSet u v w j = oddSet u v w (p j) := by
  rintro ⟨p,h⟩
  have z : u+v+w=0 := by
    have t := (h 0).symm
    generalize p 0=j at t
    fin_cases j
    · exact False.elim (a t)
    · exact False.elim (b t)
    · exact False.elim (c t)
    · exact t
  have r := h 1
  generalize p 1=j at r
  fin_cases j
  · exact b (add_left_cancel (show u+v=u+0 by rw [add_zero];exact r))
  · exact a (add_right_cancel (show u+v=0+v by rw [zero_add];exact r))
  · change u+v=w at r
    rw [r] at z
    exact c (by funext i;have k := congrFun z i;simp only [Pi.add_apply,Pi.zero_apply] at k ⊢;linarith)
  · exact c (add_left_cancel (show u+v+w=u+v+0 by rw [add_zero];exact r.symm))

theorem matched (u v w : Space d) (f : Space d →ₗ[ℝ] ℝ) (h : f u=0 ∨ f v=0 ∨ f w=0) :
    ∃ σ : Perm S, ∀ i, f (evenSet u v w i) = f (oddSet u v w (σ i)) := by
  rcases h with t|t|t
  · refine ⟨1,fun i => ?_⟩
    fin_cases i
    · exact (map_zero f).trans t.symm
    · exact (map_add f u v).trans (by rw [t,zero_add];rfl)
    · exact (map_add f u w).trans (by rw [t,zero_add];rfl)
    · change f (v+w) = f (u+v+w);simp [t]
  · let s : Perm S := (swap 0 1).trans (swap 2 3)
    have e : ∀ i, s i = ![1,0,3,2] i := by unfold s;decide
    refine ⟨s,fun i => ?_⟩
    rw [e]
    fin_cases i
    · change f 0=f v;simp [t]
    · change f (u+v)=f u;simp [t]
    · change f (u+w)=f (u+v+w);simp [t]
    · change f (v+w)=f w;simp [t]
  · let s : Perm S := (swap 0 2).trans (swap 1 3)
    have e : ∀ i, s i = ![2,3,0,1] i := by unfold s;decide
    refine ⟨s,fun i => ?_⟩
    rw [e]
    fin_cases i
    · change f 0=f w;simp [t]
    · change f (u+v)=f (u+v+w);simp [t]
    · change f (u+w)=f u;simp [t]
    · change f (v+w)=f v;simp [t]
end
end Q122
#print axioms Q122.parity
#print axioms Q122.matched

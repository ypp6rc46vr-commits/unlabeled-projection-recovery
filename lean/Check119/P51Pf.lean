import Check119.P50Setup
namespace P51
open Module
noncomputable section
abbrev Alt := Fin 6 → ℝ
abbrev V := Fin 4 → ℝ
def pf (x : Alt) := x 0*x 5-x 1*x 4+x 2*x 3
def polar (x y : Alt) := pf (x+y)-pf x-pf y
def adj (x : Alt) : Alt := ![-x 5,x 4,-x 3,-x 2,x 1,-x 0]
def act (x : Alt) (v : V) : V :=
  ![x 0*v 1+x 1*v 2+x 2*v 3, -x 0*v 0+x 3*v 2+x 4*v 3,
    -x 1*v 0-x 3*v 1+x 5*v 3, -x 2*v 0-x 4*v 1-x 5*v 2]

theorem multiply (x : Alt) (v : V) :
    act x (act (adj x) v) = pf x • v ∧ act (adj x) (act x v) = pf x • v := by
  constructor <;> funext i <;> fin_cases i <;> simp [act,adj,pf] <;> ring

theorem mix (x y : Alt) (v : V) :
    act x (act (adj y) v) + act y (act (adj x) v) = polar x y • v := by
  funext i; fin_cases i <;> simp [act,adj,pf,polar] <;> ring

theorem linear (x : Alt) (a : ℝ) (v : V) : act x (a • v) = a • act x v := by
  funext i; fin_cases i <;> simp [act] <;> ring

theorem null (x : Alt) : act x 0 = 0 := by funext i; fin_cases i <;> simp [act]

theorem vanish (x : Alt) (p : pf x = 0) {v : V} (inX : v ∈ Set.range (act x)) :
    act (adj x) v = 0 := by
  obtain ⟨z,rfl⟩ := inX
  rw [(multiply x z).2,p,zero_smul]

theorem common (x y : Alt) (p : pf x=0) (q : pf y=0) (v : V) (nz : v ≠ 0)
    (inX : v ∈ Set.range (act x)) (inY : v ∈ Set.range (act y)) : polar x y = 0 := by
  have h := mix x y v
  rw [vanish x p inX,vanish y q inY,null,null,add_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_right nz

theorem cayley (x y : Alt) (p : pf x=0) (c : ℝ) (w : V)
    (nz : act y w ≠ 0) (inX : act y w ∈ Set.range (act x))
    (h : act x w = c • act y w) : polar x y = c*pf y := by
  have e := mix x y (act y w)
  rw [vanish x p inX,null,add_zero,(multiply y w).2,linear,h,smul_smul,mul_comm] at e
  exact (smul_left_injective ℝ nz) e.symm

theorem five_cycle (x y : Alt) (p : pf x=0) (c : ℝ) (O g : V → V) (v : V)
    (nz : v ≠ 0) (same : O v = g v) (free : ∀ u,g u=u → u=0)
    (plane : ∀ u,u-O u ∈ Set.range (act x))
    (rot : ∀ u,act x (u+O u) = c • (u-O u))
    (perm : ∀ u,act y (u+g u) = u-g u) : polar x y = c*pf y := by
  apply cayley x y p c (v+g v)
  · rw [perm];exact sub_ne_zero.mpr (fun e => nz (free v e.symm))
  · rw [perm,←same];exact plane _
  · rw [perm,←same,rot]
end
end P51

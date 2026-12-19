import Check119.Cyclic122Second
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset Matrix
open scoped Classical
structure Scene (d : ℕ) (F T : Finset ℝ) (σ : Matching) (a u : Six Pol) : Prop where
  large : 3*d+1 ≤ T.card
  degree : Bound a d
  max : ∃ x,Bound x 0 ∧ gram a x≠0 ∧ (gram a x).natDegree=d
  unit : gram a u=1
  norm : gram a a=0
  prod : cubic a=0
  nz : quart a ≠ 0
  roots : ∀ x ∈ T,eval x (quart a)=0
  fixed : ∀ x ∈ F,∀ j,eval x (row σ x a j)=0

abbrev B6 (r : ℕ) := Fin r → Six Pol
def space {r : ℕ} (v : B6 r) := span FF (Set.range (fun i => castV (v i)))
def Simple {r : ℕ} (v : B6 r) (a : Six Pol) :=
  space v ⊓ form.orthogonal (space v) = span FF {castV a}

structure Frame (d : ℕ) (F G : Finset ℝ) (σ : Matching) (a : Six Pol)
    {r : ℕ} (v : B6 r) (ν : Fin r → ℕ) : Prop where
  small : ∀ i,ν i ≤ d
  deg : ∀ i,Bound (v i) (ν i)
  inside : a ∈ span Pol (Set.range v)
  li : LinearIndependent FF (fun i => castV (v i))
  tan : ∀ i,v i ∈ tangent a F σ
  count : G.card+1+∑ i,ν i ≤ r*(d+1)

variable {d r : ℕ} {F G T : Finset ℝ} {σ : Matching} {a u : Six Pol} {A : Family}
  {v : B6 r} {ν : Fin r → ℕ}
theorem frame (h : Scene d F T σ a u) (f : Free A G)
    (z : ∀ x ∈ G,eval x (quart a)=0) (fix : ∀ x ∈ F,∀ b : A,b.val x=0) :
    ∃ (r : ℕ) (v : B6 r) (ν : Fin r → ℕ), Frame d F G σ a v ν := by
  obtain ⟨r,c,t,l,b,s⟩ := tangent_degrees h.nz f z h.degree h.norm h.prod h.fixed fix
  exact ⟨r,fun i => (c i).2,fun i => (c i).1,fun i => (t i).1,fun i => (t i).2.2,
    inside b,l,fun i => (t i).2.1,s⟩

theorem Frame.dim (c : Frame d F G σ a v ν) : finrank FF (space v)=r := by
  rw [space,finrank_span_eq_card c.li,Fintype.card_fin]
theorem Frame.mem (c : Frame d F G σ a v ν) : castV a ∈ space v := cast_span c.inside
theorem Frame.perp (c : Frame d F G σ a v ν) :
    castV a ∈ form.orthogonal (space v) := cast_perp (fun i => (c.tan i).1)
theorem Frame.orth (c : Frame d F G σ a v ν) :
    castV (normal a) ∈ form.orthogonal (space v) := cast_perp (fun i => (c.tan i).2.1)

theorem Scene.degree4 (h : Scene d F T σ a u) : (quart a).natDegree ≤ 4*d := by
  have t (i j) : (a i*a j).natDegree ≤ d+d :=
    (natDegree_mul_le ..).trans (Nat.add_le_add (h.degree i) (h.degree j))
  have n : Bound (normal a) (d+d) := by intro i;fin_cases i <;> exact t _ _
  exact (gram_degree n n).trans (by omega)
theorem Scene.nzA (h : Scene d F T σ a u) : castV a ≠ 0 := by
  intro e
  have s := gram_cast a u
  rw [e,h.unit,map_one] at s
  simp [gram] at s
theorem Scene.nzN (h : Scene d F T σ a u) :
    gram (castV (normal a)) (castV (normal a)) ≠ 0 := by
  rw [gram_cast]
  exact fun e => h.nz ((IsFractionRing.injective Pol FF) (e.trans (map_zero _).symm))

theorem ranks (h : Scene d F T σ a u) (c : Frame d F G σ a v ν) :
    1 ≤ r ∧ r ≤ 4 ∧ (r=4 → Simple v a) := by
  have t := two_perp c.mem c.orth c.perp h.nzA h.nzN
  rwa [c.dim] at t

theorem border_cast (v : B6 r) (u : Six Pol) :
    algebraMap Pol FF (border v u u) = border (fun i => castV (v i)) (castV u) (castV u) := by
  unfold border
  rw [RingHom.map_det]
  congr 1
  ext i j
  change algebraMap Pol FF (gram (prepend u v i) (prepend u v j)) = _
  rw [←gram_cast]
  have s (k) : castV (prepend u v k)=prepend (castV u) (fun i => castV (v i)) k := by
    cases k using Fin.cases <;> rfl
  rw [s,s];rfl

theorem border_cost (h : Scene d F T σ a u) (c : Frame d F G σ a v ν) (w : Simple v a) :
    border v u u ≠ 0 ∧ nodeprod F ^ (r-1) ∣ border v u u ∧
    (border v u u).natDegree+2*d ≤ 2*∑ i,ν i := by
  have z : border v u u ≠ 0 := by
    intro e
    apply border_rank (v:=fun i => castV (v i)) c.mem
      (fun i => (sym _ _).trans ((gram_cast _ _).trans (by rw [(c.tan i).1,map_zero])))
      ((gram_cast _ u).trans (by rw [h.unit,map_one])) c.li w
    rw [←border_cast,e,map_zero]
  refine ⟨z,border_dvd (fun i j => gram_dvd (c.tan i) (c.tan j)) _ _,?_⟩
  obtain ⟨x,l,n,g⟩ := h.max
  have t := border_bound c.deg l
  have ne : a ≠ 0 := fun e => n (by simp [e,gram])
  rw [border_factor ne c.inside (fun i => (sym _ _).trans (c.tan i).1) h.unit x,
    natDegree_mul z (pow_ne_zero _ n),natDegree_pow,g] at t
  exact t
end Cyclic122
#print axioms Cyclic122.frame
#print axioms Cyclic122.ranks
#print axioms Cyclic122.border_cost

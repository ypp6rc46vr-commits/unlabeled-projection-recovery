import Check119.F51CubeGrid
namespace F51Cube
open P50 Finset
noncomputable section
variable {n : ℕ} {X Y : Cloud n} {v : Point} {a b : Coord}

def shadow (v : Point) (a : Coord) (x : Point) : Point :=
  fun k => v a*x k - v k*x a

def Parallel (X Y : Cloud n) (p : Equiv.Perm (Fin n)) (v : Point) :=
  ∀ i, ∃ t : ℝ, X i - Y (p i)=t • v

theorem Parallel.same {p : Equiv.Perm (Fin n)} (h : Parallel X Y p v) (a : Coord) :
    Same (shadow v a ∘ X) (shadow v a ∘ Y) := by
  refine ⟨p,fun i => funext fun k => ?_⟩
  obtain ⟨t,e⟩ := h i
  have eq (j) : X i j - Y (p i) j = t * v j := congrFun e j
  simp only [Function.comp_apply,shadow]
  linear_combination v a * eq k - v k * eq a

theorem other {S : Finset ℝ} {x y z : ℝ} (small : S.card ≤ 2)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (yx : y ≠ x) (zx : z ≠ x) : y=z := by
  by_contra ne
  have h : ({y,z,x} : Finset ℝ) ⊆ S := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> assumption
  have c := (card_le_card h).trans small
  simp [ne,yx,zx] at c

theorem Grid.no_diagonal (g : Grid X Y) (off : ∀ i j, X i ≠ Y j)
    (hn : 0 < n) (up : n ≤ 5) (ab : a≠b) (va : v a ≠ 0) (vb : v b ≠ 0)
    (eq : Same (shadow v a ∘ X) (shadow v a ∘ Y)) : False := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨q,hq⟩ := g a
  obtain ⟨p,hp⟩ := eq
  obtain ⟨j,hj⟩ := p.surjective (q i)
  have es (t k) : v a * X t k - v k * X t a = v a * Y (p t) k - v k * Y (p t) a :=
    congrFun (hp t) k
  have ma (t) : Y (p t) a ≠ X t a := by
    intro e
    apply off t (p t)
    funext k
    apply mul_left_cancel₀ va
    have u := es t k
    rw [e] at u
    linarith only [u]
  have mb (t) : Y (p t) b ≠ X t b := by
    intro e
    apply ma t
    apply mul_left_cancel₀ vb
    have u := es t b
    rw [e] at u
    linarith
  have sm (c) : (vals X c).card ≤ 2 := by have := g.no_single off c;omega
  have hi (t c) : X t c ∈ vals X c := mem_image_of_mem _ (mem_univ t)
  have qa : Y (p j) a ≠ X i a := by
    rw [hj]
    intro e
    apply off i (q i)
    funext k
    by_cases ka : k=a
    · rw [ka,e]
    exact hq i k ka
  have ay := other (sm a) (hi i a) (g.in_vals a (p j)) (g.in_vals a (p i)) qa (ma i)
  have ax := other (sm a) (g.in_vals a (p i)) (hi j a) (hi i a)
    (by rw [←ay];exact (ma j).symm) (ma i).symm
  have by' : Y (p j) b = X i b := by rw [hj,hq i b ab.symm]
  have bx := other (sm b) (hi i b) (hi j b) (g.in_vals b (p i))
    (by rw [←by'];exact (mb j).symm) (mb i)
  have t := es j b
  rw [ay,ax,by',bx] at t
  apply ma i
  apply mul_left_cancel₀ vb
  linarith only [t,es i b]

end
end F51Cube
#print axioms F51Cube.Parallel.same
#print axioms F51Cube.other
#print axioms F51Cube.Grid.no_diagonal

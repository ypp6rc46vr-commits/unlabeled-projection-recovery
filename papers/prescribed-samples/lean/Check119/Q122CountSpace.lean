import Check119.Q122CountAnnihilator
import Check119.Q122Cube
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace Q122Count
noncomputable section
open Finset Equiv Module Cube122
variable {I : Type} [Fintype I] {d : ℕ}
  {X Y : S → Space d} {σ : I → Perm S}

abbrev Pair := (S → ℝ) × (S → ℝ)
def sums : Pair →ₗ[ℝ] ℝ × ℝ where
  toFun z := (∑ j,z.1 j, ∑ j,z.2 j)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [mul_sum]
def linearComb (X : S → Space d) : (S → ℝ) →ₗ[ℝ] Space d where
  toFun z := ∑ j,z j • X j
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_smul]
def relation (X Y : S → Space d) :=
  LinearMap.ker sums ⊓ LinearMap.ker
    (((linearComb X).comp (LinearMap.fst ℝ _ _)) + ((linearComb Y).comp (LinearMap.snd ℝ _ _)))

theorem six : finrank ℝ (LinearMap.ker sums) = 6 := by
  have onto : Function.Surjective sums := by
    rintro ⟨x,y⟩
    refine ⟨(fun _ => x/4,fun _ => y/4),?_⟩
    simp [sums,S];ring;trivial
  have h := LinearMap.finrank_range_add_finrank_ker sums
  rw [LinearMap.range_eq_top.mpr onto,finrank_prod] at h
  simp [S,finrank_prod] at h
  omega

theorem inside (cx : ∑ j,X j = 0) (cy : ∑ j,Y j = 0) :
    LinearMap.range (pairMap X Y) ≤ LinearMap.ker sums := by
  rintro _ ⟨z,rfl⟩
  rw [LinearMap.mem_ker]
  change (∑ j,pairing d z (X j),∑ j,pairing d z (Y j)) = _
  rw [← map_sum,← map_sum,cx,cy,map_zero];rfl

theorem squareZero (u : S → ℝ) (h : (∑ j, u j*u j) ≤ 0) : u = 0 := by
  funext i
  have e := (single_le_sum (f:=fun j => u j*u j) (fun j _ => mul_self_nonneg _) (mem_univ i)).trans h
  change u i = 0
  nlinarith

theorem perpendicular (X Y : S → Space d) :
    LinearMap.range (pairMap X Y) ⊓ relation X Y = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro c ⟨⟨z,rfl⟩,_,h⟩
  let u := (pairMap X Y z).1
  let w := (pairMap X Y z).2
  change (∑ j,u j • X j) + (∑ j,w j • Y j) = 0 at h
  have t := congrArg (pairing d z) h
  simp only [map_add,map_sum,map_smul,smul_eq_mul,map_zero] at t
  change (∑ j, u j*u j) + (∑ j, w j*w j) = 0 at t
  have p : 0 ≤ ∑ j, u j*u j := sum_nonneg fun j _ => mul_self_nonneg _
  have q : 0 ≤ ∑ j, w j*w j := sum_nonneg fun j _ => mul_self_nonneg _
  exact Prod.ext (squareZero u (by linarith)) (squareZero w (by linarith))

theorem small (rk : 5 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ j,X j = 0) (cy : ∑ j,Y j = 0) :
    finrank ℝ (relation X Y) ≤ 1 := by
  have t := (LinearMap.range (pairMap X Y)).finrank_sup_add_finrank_inf_eq (relation X Y)
  rw [perpendicular,finrank_bot,add_zero] at t
  have l := Submodule.finrank_mono (show LinearMap.range (pairMap X Y) ⊔ relation X Y ≤ LinearMap.ker sums
    from sup_le (inside cx cy) inf_le_left)
  rw [six,t] at l
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right rk _).trans l : 5 + finrank ℝ (relation X Y) ≤ 5+1)
end
end Q122Count
#print axioms Q122Count.six
#print axioms Q122Count.inside
#print axioms Q122Count.squareZero
#print axioms Q122Count.perpendicular
#print axioms Q122Count.small

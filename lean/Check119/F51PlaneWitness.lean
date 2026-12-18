import Check119.P50Cancel
import Mathlib.Tactic.FinCases
namespace F51Plane
open P50 Finset Tri119
noncomputable section

abbrev Dir := Fin 4 × Fin 2 → ℝ
abbrev Point := Fin 2 → ℝ
def π (i : Fin 4) : Fin 5 → Fin 5 :=
  ![![0,1,2,3,4],![1,0,3,4,2],![2,4,0,1,3],![3,2,4,0,1]] i

theorem permutes (i : Fin 4) : Function.Bijective (π i) := by
  apply Finite.injective_iff_bijective.mp
  fin_cases i <;> unfold Function.Injective <;> decide

def a (t : ℝ) : Fin 5 → ℝ := ![0,-(1-t)^2,-1,-t^2,-(t^2-t+1)]
def b (t : ℝ) : Fin 5 → ℝ := ![0,1-t,2-t,1,t]

theorem separated (t : ℝ) (nt : t ≠ 0) (nu : t ≠ 1) (j : Fin 5) :
    a t 0 ≠ a t j ∨ b t (π 1 0) ≠ b t j := by
  fin_cases j
  · right;change 1-t ≠ 0;exact sub_ne_zero.mpr nu.symm
  · left;change (0:ℝ) ≠ -(1-t)^2
    exact (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr nu.symm))).symm
  · left;change (0:ℝ) ≠ -1;norm_num
  · left;change (0:ℝ) ≠ -t^2;exact (neg_ne_zero.mpr (pow_ne_zero _ nt)).symm
  · left;change (0:ℝ) ≠ -(t^2-t+1);nlinarith [sq_nonneg (2*t-1)]

theorem match_eq (t : ℝ) (i : Fin 4) (x y : ℝ)
    (hx : i=0 → y=0) (hy : i=1 → x=0)
    (he : i=2 → x=y) (ht : i=3 → y=x*t) (j : Fin 5) :
    x * a t j + y * b t (π 1 j) = x * a t (π i j) + y * b t (π i j) := by
  fin_cases i
  · rw [hx rfl];fin_cases j <;> simp [a,π]
  · rw [hy rfl,zero_mul,zero_mul];rfl
  · rw [he rfl];fin_cases j <;> simp [a,b,π] <;> ring
  · rw [ht rfl];fin_cases j <;> simp [a,b,π] <;> ring

def lin (u w : Point) (x y : ℝ) := x • u + y • w

theorem lin_proj (v : Dir) (u w : Point) (x y : ℝ) (i : Fin 4) :
    proj v (lin u w x y) i = proj v u i * x + proj v w i * y := by
  simp only [lin,proj,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem witness (v : Dir) (u w : Point) (t : ℝ) (nt : t ≠ 0) (nu : t ≠ 1)
    (xu : proj v u 0 ≠ 0) (xw : proj v w 0 = 0)
    (yu : proj v u 1 = 0) (yw : proj v w 1 ≠ 0)
    (z : proj v u 2 = proj v w 2) (s : proj v w 3 = proj v u 3 * t) :
    ¬ works v := by
  intro hw
  let X := fun j => lin u w (a t j) (b t (π 1 j))
  let Y := fun j => lin u w (a t j) (b t j)
  have common (i) : Same (fun j => proj v (X j) i) (fun j => proj v (Y j) i) := by
    refine ⟨Equiv.ofBijective _ (permutes i),fun j => ?_⟩
    change proj v (lin _ _ _ _) i = proj v (lin u w (a t (π i j)) (b t (π i j))) i
    rw [lin_proj,lin_proj]
    exact match_eq t i _ _ (by rintro rfl;exact xw) (by rintro rfl;exact yu)
      (by rintro rfl;exact z) (by rintro rfl;exact s) j
  obtain ⟨g,h⟩ := hw X Y common
  have e (i) := congrArg (fun p => proj v p i) (h 0)
  simp only [X,Y,lin_proj] at e
  rcases separated t nt nu (g 0) with r|r
  · exact r (mul_left_cancel₀ xu (by simpa [xw] using e 0))
  · exact r (mul_left_cancel₀ yw (by simpa [yu] using e 1))

end
end F51Plane
#print axioms F51Plane.permutes
#print axioms F51Plane.separated
#print axioms F51Plane.match_eq
#print axioms F51Plane.lin_proj
#print axioms F51Plane.witness

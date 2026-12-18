import Check119.Q122Latin
namespace Q122Latin
open Matrix MvPolynomial Finset
abbrev R := H × H
abbrev T := H × Fin 2
noncomputable section
def dx (p q : R) : MvPolynomial T ℚ := if p = q then 1 else 0
def mat (s : Tab) : Matrix R R (MvPolynomial T ℚ) := Matrix.of fun ia k =>
  let i := ia.1
  let a := ia.2
  if (i,a) = (2,3) then dx (0,2) k else
  if (i,a) = (3,3) then dx (0,3) k else
    X (i,0)*(dx (a,0) k-dx (s i a,2) k) + X (i,1)*(dx (a,1) k-dx (s i a,3) k)

def test (s : Tab) (v : T → ℝ) (z : R → ℝ) (i a : H) : ℝ :=
  if (i,a) = (2,3) then z (0,2) else
  if (i,a) = (3,3) then z (0,3) else
    v (i,0)*(z (a,0)-z (s i a,2)) + v (i,1)*(z (a,1)-z (s i a,3))

theorem apply_mat (s : Tab) (v : T → ℝ) (z : R → ℝ) (i a : H) :
    (((mat s).map (aeval v)) *ᵥ z) (i,a) = test s v z i a := by
  simp only [mulVec,dotProduct,Matrix.map_apply,mat,Matrix.of_apply,test]
  simp only [map_mul,map_add,map_sub,aeval_X,apply_ite (aeval v)]
  split_ifs <;> simp [dx,ite_mul,sub_mul,add_mul,mul_sub,sum_add_distrib,sum_sub_distrib]
def probe : T → ℝ := fun x => if x.2 = 0 then (if x.1 = 1 then 0 else 1)
  else if x.1 = 0 then 0 else if x.1 = 3 then 3 else 1
end
end Q122Latin
#print axioms Q122Latin.apply_mat

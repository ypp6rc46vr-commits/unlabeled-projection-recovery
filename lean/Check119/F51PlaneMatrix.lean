import Check119.F51PlaneConnect
namespace F51Plane
open P50 Matrix MvPolynomial Finset
noncomputable section

theorem transport {R C T : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C (MvPolynomial T ℚ)) (w v : T → ℝ) (alg : AlgebraicIndependent ℚ v)
    (inj : ∀ z, (A.map (aeval w)).mulVec z = 0 → z = 0) (x : C → ℝ)
    (eq : (A.map (aeval v)).mulVec x = 0) : x=0 := by
  have gram (u : T → ℝ) :
      (Aᵀ*A).map (aeval u) = (A.map (aeval u))ᵀ * A.map (aeval u) :=
    Matrix.map_mul (f := (aeval u).toRingHom)
  have good : ((Aᵀ*A).map (aeval w)).det ≠ 0 := by
    rw [gram]
    intro h
    obtain ⟨z,ne,me⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    change z ∈ LinearMap.ker ((A.map (aeval w))ᵀ * A.map (aeval w)).mulVecLin at me
    rw [ker_mulVecLin_transpose_mul_self] at me
    exact ne (inj z me)
  by_contra bad
  apply Q122Count.invertibleAt v alg _ w good
  rw [gram]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,bad,by rw [←mulVec_mulVec,eq,mulVec_zero]⟩

abbrev T := H × Fin 2
abbrev Col := Bool × H × Fin 2
abbrev Row := (H × H) ⊕ Fin 2
abbrev Pol := MvPolynomial T ℚ

def basis (c k : Col) : Pol := if c=k then 1 else 0

def mat (σ : Matching) : Matrix Row Col Pol := Matrix.of fun r k => match r with
  | .inr i => basis (false,0,i) k
  | .inl (i,a) =>
    MvPolynomial.X (i,0) * (basis (false,a,0) k - basis (true,σ i a,0) k) +
    MvPolynomial.X (i,1) * (basis (false,a,1) k - basis (true,σ i a,1) k)

def test (σ : Matching) (v : T → ℝ) (z : Col → ℝ) (i a : H) :=
    v (i,0)*(z (false,a,0)-z (true,σ i a,0)) +
    v (i,1)*(z (false,a,1)-z (true,σ i a,1))

theorem apply_basis (v : T → ℝ) (z : Col → ℝ) (c : Col) :
    ∑ k, aeval v (basis c k) * z k = z c := by
  simp [basis,ite_mul]

theorem apply_mat (σ : Matching) (v : T → ℝ) (z : Col → ℝ) :
    (mat σ |>.map (aeval v)).mulVec z = 0 ↔
      (∀ i a, test σ v z i a = 0) ∧ (∀ j, z (false,0,j)=0) := by
  have row (i a) : (mat σ |>.map (aeval v)).mulVec z (.inl (i,a)) = test σ v z i a := by
    simp only [mulVec,dotProduct,Matrix.map_apply,mat,Matrix.of_apply,map_add,map_mul,map_sub,
      aeval_X,add_mul,mul_assoc,sub_mul,sum_add_distrib,←mul_sum,sum_sub_distrib,apply_basis,test]
  have pin (j) : (mat σ |>.map (aeval v)).mulVec z (.inr j) = z (false,0,j) := apply_basis v z (false,0,j)
  constructor
  · intro e
    exact ⟨fun i a => (row i a).symm.trans (congrFun e _),
      fun j => (pin j).symm.trans (congrFun e _)⟩
  rintro ⟨t,p⟩
  funext r
  rcases r with ⟨i,a⟩|j
  · exact (row i a).trans (t i a)
  exact (pin j).trans (p j)

end
end F51Plane
#print axioms F51Plane.transport
#print axioms F51Plane.apply_basis
#print axioms F51Plane.apply_mat

import Check119.Q122RectRank
import Check119.Q122ParamNorm
namespace Rect122
noncomputable section
open Cube122 Module Equiv Tri119
variable {d : ℕ} {X Y : S → Space d} {s t : Perm S}

def coeffX (u v : ℝ) : S → Fin 3 → ℝ :=
  ![![1,1,1],![-1,-1,1],![u,v,-1],![-u,-v,-1]]
def coeffY (u v : ℝ) : S → Fin 3 → ℝ :=
  ![![-1,1,1],![1,-1,1],![-u,v,-1],![u,-v,-1]]

theorem coeff_mem (K : IntermediateField ℚ ℝ) {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K)
    (i : S) (j : Fin 3) : coeffX u v i j ∈ K ∧ coeffY u v i j ∈ K := by
  fin_cases i <;> fin_cases j <;> simp [coeffX,coeffY,hu,hv]

def Form.rows (p : Form X Y s t) : Fin 3 → Space d := ![p.A,p.B,p.C]

theorem Form.linX (p : Form X Y s t) (i : S) (j : Fin d) :
    X i j=∑ k,coeffX p.u p.v (p.p.symm i) k * p.rows k j := by
  obtain ⟨l,rfl⟩ := p.p.surjective i
  rw [p.xs,Equiv.symm_apply_apply]
  fin_cases l <;> simp [rows,coeffX,Fin.sum_univ_succ] <;> ring

theorem Form.linY (p : Form X Y s t) (i : S) (j : Fin d) :
    Y i j=∑ k,coeffY p.u p.v (p.p.symm (s.symm i)) k * p.rows k j := by
  obtain ⟨m,rfl⟩ := s.surjective i
  obtain ⟨l,rfl⟩ := p.p.surjective m
  rw [p.ys,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  fin_cases l <;> simp [rows,coeffY,Fin.sum_univ_succ] <;> ring

variable {I : Type} [Fintype I] {V : I × Fin d → ℝ} {σ : I → Perm S}
theorem Form.bound (p : Form X Y s t) (alg : AlgebraicIndependent ℚ V)
    (h : ∀ i a,proj V (X a) i=proj V (Y (σ i a)) i)
    (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    {l : ℕ} (K : IntermediateField ℚ ℝ) (le : Algebra.trdeg ℚ K ≤ l)
    (hu : p.u ∈ K) (hv : p.v ∈ K) :
    (∑ i,finrank ℝ (line X Y (σ i))) < 3*d+l := by
  let A := fun i a => Y (σ i a)-X a
  let D := fun i a k => coeffY p.u p.v (p.p.symm (s.symm (σ i a))) k -
    coeffX p.u p.v (p.p.symm a) k
  have mem (i a k) : D i a k ∈ K :=
    K.sub_mem (coeff_mem K hu hv _ _).2 (coeff_mem K hu hv _ _).1
  have fact (i a j) : A i a j=∑ k,D i a k*p.rows k j := by
    simp only [A,D,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,p.linX,p.linY]
  have zero (i a) : (∑ j,A i a j*V (i,j))=0 := by
    change (Y (σ i a)-X a) ⬝ᵥ (fun k => V (i,k))=0
    rw [dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (h i a).symm
  have nz : ∃ k j,p.rows k j≠0 := by
    obtain ⟨z,q⟩ := p.surj rk ![1,0,0]
    have a : pairing d z p.A=1 := congrFun q 0
    have ne : p.A ≠ 0 := by intro e;rw [e,map_zero] at a;exact zero_ne_one a
    obtain ⟨j,u⟩ := Function.ne_iff.mp ne
    exact ⟨0,j,u⟩
  have e := Q122.factor_bound V alg A zero K le D mem p.rows nz fact
  simp_rw [Matrix.rank_eq_finrank_span_row] at e
  exact e
end
end Rect122
#print axioms Rect122.Form.bound

import Check119.M122LowDelta
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
noncomputable section
namespace M122Jac
open Polynomial Module TrivSqZeroExt
abbrev Idx := Fin 3
abbrev Grid (V : Type) := Idx → Idx → V
abbrev Param (K : Type) [Field K] (e : Grid ℕ) :=
  (Fin 4 → K) × (∀ i j, degreeLT K (e i j))
variable {K : Type} [Field K] {e : Grid ℕ} {D : ℕ}
instance polyFinite (K : Type) [Field K] (d : ℕ) : FiniteDimensional K (degreeLT K d) :=
  (degreeLTEquiv K d).symm.finiteDimensional

theorem dim (K : Type) [Field K] (hr : ∀ i, ∑ j, e i j = D) :
    finrank K (Param K e) = 3*D+4 := by
  unfold Param
  rw [finrank_prod,finrank_pi,Fintype.card_fin,finrank_pi_fintype]
  have hd (d : ℕ) : finrank K (degreeLT K d) = d := by
    rw [(degreeLTEquiv _ _).finrank_eq,finrank_pi,Fintype.card_fin]
  simp_rw [finrank_pi_fintype,hd,hr]
  simp [Idx,add_comm]

def da (u : Fin 4 → K) : Idx → K := ![0,u 0,u 1]
def db (u : Fin 4 → K) : Idx → K := ![u 2,u 3,u 0+u 1-u 2-u 3]

theorem normal (a b : Idx → K) (z : a 0 = 0) (eq : ∑ i, a i = ∑ i, b i) :
    ∃ u, da u = a ∧ db u = b := by
  simp [Idx,Fin.sum_univ_succ,z] at eq
  refine ⟨![a 1,a 2,b 0,b 1],?_,?_⟩
  · funext i
    fin_cases i
    · exact z.symm
    · rfl
    · rfl
  · funext i
    fin_cases i
    · rfl
    · rfl
    · change a 1+a 2-b 0-b 1=b 2
      rw [eq];abel

def jets (a u : Idx → K) : TrivSqZeroExt K K :=
  ∏ i, ((a i,a i*u i) : TrivSqZeroExt K K)
theorem jets_eval (a u : Idx → K) :
    jets a u = ((∏ i, a i),(∏ i, a i)*(∑ i, u i)) := by
  apply TrivSqZeroExt.ext
  · simp [jets,Idx,Fin.prod_univ_succ]
  · simp [jets,Idx,Fin.prod_univ_succ,Fin.sum_univ_succ];ring

theorem product_iff (a b : Idx → K) (eq : ∏ i, a i = ∏ i, b i)
    (nz : ∏ i, a i ≠ 0) (u : Fin 4 → K) (t : K) :
    jets a (da u) = jets b ![u 2,u 3,t] ↔ t = u 0+u 1-u 2-u 3 := by
  rw [jets_eval,jets_eval,←eq]
  constructor
  · intro h
    have e := mul_left_cancel₀ nz (congrArg TrivSqZeroExt.snd h)
    simp [Idx,da,Fin.sum_univ_succ] at e
    rw [e];abel
  · rintro rfl
    apply TrivSqZeroExt.ext
    · rfl
    simp [da,Idx,Fin.sum_univ_succ]

theorem absolute (a b : Idx → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (v : Fin 4 → K) : ∃ u, a 1 * da u 1 = v 0 ∧ a 2 * da u 2 = v 1 ∧
     b 0 * db u 0 = v 2 ∧ b 1 * db u 1 = v 3 := by
  refine ⟨![v 0/a 1,v 1/a 2,v 2/b 0,v 3/b 1],?_⟩
  simp [da,db,mul_div_cancel₀,ha,hb]

theorem low_part {n : ℕ} {p : K[X]} (mon : p.Monic) (dp : p.natDegree = n)
    (q : K[X]) (dq : q.natDegree ≤ n) : q - q.coeff n • p ∈ degreeLT K n := by
  rw [mem_degreeLT,degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub,coeff_smul,smul_eq_mul]
  rcases eq_or_lt_of_le hj with rfl|lt
  · rw [←dp,mon.coeff_natDegree,mul_one,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (dq.trans_lt lt),
      coeff_eq_zero_of_natDegree_lt (dp.le.trans_lt lt),mul_zero,sub_zero]
end M122Jac
#print axioms M122Jac.dim
#print axioms M122Jac.normal
#print axioms M122Jac.product_iff
#print axioms M122Jac.absolute
#print axioms M122Jac.low_part

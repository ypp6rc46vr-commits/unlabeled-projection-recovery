import Check119.M122JacRank
import Check119.M122JacLift
noncomputable section
namespace M122Jac
open Polynomial Module Finset TrivSqZeroExt
variable {K : Type} [Field K] {e : Grid ℕ} {D : ℕ}
    {a b : Idx → K} {h : Grid K[X]}
def dpoly (d : Derivation ℤ K K) : Derivation ℤ K[X] K[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

@[simp] theorem dcoeff (d : Derivation ℤ K K) (p : K[X]) (i : ℕ) :
    (dpoly d p).coeff i = d (p.coeff i) := rfl
@[simp] theorem dC (d : Derivation ℤ K K) (x : K) :
    dpoly d (C x) = C (d x) := by
  ext i
  simp [coeff_C,apply_ite d]

def asJet {A : Type} [CommRing A] (d : Derivation ℤ A A) : A →+* TrivSqZeroExt A A where
  toFun x := (x,d x)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' _ _ := by apply TrivSqZeroExt.ext <;> simp
  map_mul' _ _ := by apply TrivSqZeroExt.ext <;> simp [Derivation.leibniz,mul_comm]

theorem dlow (d : Derivation ℤ K K) {n : ℕ} {p : K[X]} (mon : p.Monic)
    (dp : p.natDegree = n) : dpoly d p ∈ degreeLT K n := by
  rw [mem_degreeLT,degree_lt_iff_coeff_zero]
  intro m hm
  rw [dcoeff]
  rcases (dp.le.trans hm).eq_or_lt with h|h
  · rw [←h,mon.coeff_natDegree,d.map_one_eq_zero]
  · rw [coeff_eq_zero_of_natDegree_lt h,map_zero]

theorem d_root [CharZero K] (d : Derivation ℤ K K) {x : K} (p : K[X])
    (hp : p ≠ 0) (hz : eval x p = 0) (hd : dpoly d p = 0) : d x = 0 := by
  letI : Differential K := ⟨d⟩
  by_contra hn
  induction p using (measure (fun f : K[X] => f.natDegree)).wf.induction with
  | h p ih =>
    have e : d (aeval x p) = aeval x (dpoly d p) + aeval x (derivative p) * d x :=
      Differential.deriv_aeval_eq x p
    simp [hz,hd] at e
    have z : eval x (derivative p) = 0 := e.resolve_right hn
    have pd : p.natDegree ≠ 0 := by
      intro he
      rw [eq_C_of_natDegree_eq_zero he] at hz hp
      simp at hz
      exact hp (by rw [hz,map_zero])
    have n : derivative p ≠ 0 := fun t => pd (natDegree_eq_zero_of_derivative_eq_zero t)
    have zero : dpoly d (derivative p) = 0 := by
      ext i
      have hi : d (p.coeff (i+1)) = 0 := by rw [← dcoeff,hd,coeff_zero]
      simp [coeff_derivative,Derivation.leibniz,hi,d.map_natCast]
    exact ih (derivative p) (natDegree_derivative_lt pd) n z zero

end M122Jac
#print axioms M122Jac.asJet
#print axioms M122Jac.dlow
#print axioms M122Jac.d_root

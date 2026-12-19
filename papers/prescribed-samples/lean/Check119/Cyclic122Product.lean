import Check119.Cyclic122Fill
noncomputable section
namespace Cyclic122
open Polynomial Finset
def same {K : Type} (p q : Fin 4 → K) := ∃ g : Equiv.Perm (Fin 4), ∀ i,p i=q (g i)
def Works (D : ℕ) (T : Finset Node) := ∀ p q : Fin 4 → Pol,
  (∀ i,(p i).natDegree ≤ D) → (∀ i,(q i).natDegree ≤ D) →
  (∀ x ∈ T,same (read D x ∘ p) (read D x ∘ q)) → same p q

theorem identity {K : Type} [Field K] {p q : Fin 4 → K}
    (h : (∏ i,(X-C (p i))) = ∏ i,(X-C (q i))) : same p q := by
  classical
  have root (a : Fin 4 → K) :
      (∏ i, (X - C (a i))).roots = univ.val.map a := by
    rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
    simp_rw [roots_X_sub_C,Multiset.bind_singleton]
  have r := (root p).symm.trans ((congrArg Polynomial.roots h).trans (root q))
  have cnt (x : K) : Fintype.card {i // p i = x} = Fintype.card {i // q i = x} := by
    have z := congrArg (Multiset.count x) r
    simpa only [←Finset.card_def,Multiset.count_map,←Finset.filter_val,eq_comm (a:=x),Fintype.card_subtype] using z
  let a (x) := Fintype.equivOfCardEq (cnt x)
  let g := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv q))
  exact ⟨g,fun i => (a (p i) ⟨i,rfl⟩).property.symm⟩


section
variable {K : Type} [CommRing K]
def signs (a b : K) : Fin 4 → K := ![a+b,a-b,b-a,-a-b]
def lhs (p q u v : K) := signs (p*u+v*q) (u*q-p*v)
def rhs (p q u v : K) := signs (v*q-p*u) (u*q+p*v)
theorem diffprod (p q u v : K) :
    (∏ i,lhs p q u v i) - (∏ i,rhs p q u v i) = 16*paint p q*paint u v := by
  simp [lhs,rhs,signs,Fin.prod_univ_succ,paint];ring

theorem coeffs (a b : K) :
    (∏ i,(X-C (signs a b i))) =
      X^4-2*C (a^2+b^2)*X^2+C (∏ i,signs a b i) := by
  simp [signs,Fin.prod_univ_succ];ring
end

theorem when_hit (p q u v : ℝ) (h : paint p q = 0 ∨ paint u v = 0) :
    same (lhs p q u v) (rhs p q u v) := by
  have e := diffprod p q u v
  have k : (∏ i,lhs p q u v i)=(∏ i,rhs p q u v i) := sub_eq_zero.mp
    (e.trans (by rcases h with h|h <;> rw [h] <;> ring))
  have s : (p*u+v*q)^2+(u*q-p*v)^2=(v*q-p*u)^2+(u*q+p*v)^2 := by ring
  unfold lhs rhs at k ⊢
  apply identity
  rw [coeffs,coeffs,s,k]

theorem unequal (p q u v : Pol) (h : four p q ≠ 0) (k : four u v ≠ 0) :
    ¬ same (lhs p q u v) (rhs p q u v) := by
  rintro ⟨g,w⟩
  have e := diffprod p q u v
  simp_rw [w] at e
  rw [Equiv.prod_comp g (rhs p q u v),sub_self] at e
  exact mul_ne_zero (mul_ne_zero (by norm_num : (16:Pol) ≠ 0) h) k e.symm
end Cyclic122
#print axioms Cyclic122.identity
#print axioms Cyclic122.when_hit
#print axioms Cyclic122.unequal

import Check119.Cyclic122High
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre M122Jac
open scoped Classical
variable {R : Type} [CommRing R]

theorem cubic_change (a b : Six R) (t s : R) :
    cubic (t • a + s • b) = t^3*cubic a + t^2*s*gram (normal a) b +
      s^2*t*gram (normal b) a + s^3*cubic b := by
  simp [cubic,normal,gram];ring
theorem mixed_change (a b : Six R) (t s : R) :
    gram (normal (t • a + s • b)) a = 3*t^2*cubic a + 2*t*s*gram (normal a) b +
      s^2*gram (normal b) a := by
  simp [cubic,normal,gram];ring

theorem triple {K : Type} [Field K] [Infinite K] {p q : Idx → K}
    (e : ∀ t,∏ i,(t-p i)=∏ i,(t-q i)) : ∃ σ : Equiv.Perm Idx,∀ i,p i=q (σ i) := by
  have eq : (∏ i,(X-C (p i))) = ∏ i,(X-C (q i)) := by
    apply Polynomial.funext
    intro t;simpa [eval_prod] using e t
  have root (a : Idx → K) :
      (∏ i,(X-C (a i))).roots = univ.val.map a := by
    rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
    simp_rw [roots_X_sub_C,Multiset.bind_singleton]
  have r := (root p).symm.trans ((congrArg Polynomial.roots eq).trans (root q))
  have cnt (x : K) : Fintype.card {i // p i = x} = Fintype.card {i // q i = x} := by
    have z := congrArg (Multiset.count x) r
    simpa only [←Finset.card_def,Multiset.count_map,←Finset.filter_val,eq_comm (a:=x),Fintype.card_subtype] using z
  let a (x) := Fintype.equivOfCardEq (cnt x)
  let g := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv q))
  exact ⟨g,fun i => (a (p i) ⟨i,rfl⟩).property.symm⟩

theorem weighted {K : Type} [Field K] {w z : Idx → K} (n : ∀ i,w i ≠ 0)
    (m : ∑ i,w i=0) (p : ∑ i,w i*z i=0) (q : ∑ i,w i*z i^2=0) :
    ∀ i,z i=z 0 := by
  have h (x y : K) : ∑ i,w i*(z i-x)*(z i-y)=0 := by
    calc
      _ = (∑ i,w i*z i^2) - (x+y)*(∑ i,w i*z i)+x*y*(∑ i,w i) := by
        simp [Idx,Fin.sum_univ_succ];ring
      _ = 0 := by rw [m,p,q];ring
  have a := h (z 1) (z 2)
  have b := h (z 0) (z 2)
  have c := h (z 0) (z 1)
  simp [Idx,Fin.sum_univ_succ,n,sub_eq_zero] at a b c
  intro i;fin_cases i
  · rfl
  · exact b.elim id (fun e => a.elim Eq.symm (fun t => e.trans t.symm))
  · exact c.elim id (fun e => a.elim (fun t => e.trans t.symm) Eq.symm)

theorem ratios {A B : Six FF} (n : cubic A=0) (g : gram (normal A) B=0)
    (h : gram (normal B) A=0) (z : cubic B=0)
    (na : ∀ i, A i ≠ 0) :
    ∃ σ : Equiv.Perm Idx,∀ i, front B i/front A i=back B (σ i)/back A (σ i) := by
  letI : Infinite FF := Infinite.of_injective _ (IsFractionRing.injective Pol FF)
  apply triple (p:=fun i => front B i/front A i) (q:=fun i => back B i/back A i)
  intro t
  have e := cubic_change A B t (-1 : FF)
  rw [n,g,h,z] at e
  have d : ∏ i,(t*front A i-front B i)=∏ i,(t*back A i-back B i) := by
    apply sub_eq_zero.mp
    simpa [cubic,Idx,Fin.prod_univ_succ,front,back,mul_assoc,sub_eq_add_neg] using e
  have c : ∏ i,front A i=∏ i,back A i := by
    simpa [cubic,Idx,Fin.prod_univ_succ,front,back,mul_assoc,sub_eq_zero] using n
  have l (i) : front A i ≠ 0 := by fin_cases i <;> exact na _
  have r (i) : back A i ≠ 0 := by fin_cases i <;> exact na _
  have div (x y : FF) (u : x ≠ 0) : t-y/x = (t*x-y)/x := by field_simp
  simp_rw [div _ _ (l _),div _ _ (r _),prod_div_distrib,d,c]
end Cyclic122
#print axioms Cyclic122.cubic_change
#print axioms Cyclic122.mixed_change
#print axioms Cyclic122.triple
#print axioms Cyclic122.weighted
#print axioms Cyclic122.ratios

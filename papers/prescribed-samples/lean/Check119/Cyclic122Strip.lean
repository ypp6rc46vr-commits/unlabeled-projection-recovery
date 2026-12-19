import Check119.Cyclic122Sharp
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
variable {l D k : ℕ} {p q : Pol} {H G : Finset ℝ}

def Certificate (D k : ℕ) (F : Finset ℝ) :=
  ∃ l,lim D k ≤ l ∧ l<D ∧
    ∃ U : Finset ℝ, U ⊆ F ∧ D+k-1+2*l ≤ U.card ∧
      ∃ p q : Pol,p.natDegree ≤ l ∧ q.natDegree ≤ l ∧ four p q ≠ 0 ∧
        ∀ x ∈ U,eval x (four p q) = 0

theorem four_limit (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l)
    (nz : four p q ≠ 0) (z : ∀ x ∈ H,eval x (four p q)=0) : H.card ≤ 4*l := by
  simpa using common dp dq nz z (empty_subset H) (by simp)

theorem strip (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l)
    (nz : four p q ≠ 0) (z : ∀ x ∈ H,eval x (four p q)=0)
    (dis : Disjoint G H) (both : ∀ x ∈ G,eval x p=0 ∧ eval x q=0) :
    ∃ j,j+G.card=l ∧ ∃ u v : Pol,u.natDegree ≤ j ∧ v.natDegree ≤ j ∧ four u v ≠ 0 ∧
      ∀ x ∈ H,eval x (four u v)=0 := by
  induction G using Finset.induction_on generalizing l p q with
  | empty => exact ⟨l,rfl,p,q,dp,dq,nz,z⟩
  | @insert x G nx ih =>
    obtain ⟨a,b⟩ := both x (mem_insert_self ..)
    obtain ⟨u,rfl⟩ := dvd_iff_isRoot.mpr a
    obtain ⟨v,rfl⟩ := dvd_iff_isRoot.mpr b
    have eq : four ((X-C x)*u) ((X-C x)*v) = (X-C x)^4*four u v := by unfold four;ring
    rw [eq] at nz
    have n := (mul_ne_zero_iff.mp nz).2
    have e := n
    simp only [four,mul_ne_zero_iff] at e
    rw [natDegree_mul (X_sub_C_ne_zero x) e.1.1.1,natDegree_X_sub_C] at dp
    rw [natDegree_mul (X_sub_C_ne_zero x) e.1.1.2,natDegree_X_sub_C] at dq
    rw [disjoint_insert_left] at dis
    have r (y) (hy : y ∈ H) : eval y (four u v)=0 := by
      have h := z y hy
      rw [eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr
        (show y ≠ x from fun t => dis.1 (t ▸ hy))))
    have s (y) (hy : y ∈ G) : eval y u = 0 ∧ eval y v = 0 := by
      have h := both y (mem_insert_of_mem hy)
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      simpa only [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero,ne,false_or] using h
    obtain ⟨j,h,t⟩ := ih (l:=l-1) (by omega) (by omega) n r dis.2 s
    exact ⟨j,by rw [card_insert_of_notMem nx];omega,t⟩
end Cyclic122
#print axioms Cyclic122.strip

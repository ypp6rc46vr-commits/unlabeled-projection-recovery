import Check119.Cyclic122Product
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
variable {p q u v : Pol} {l s D : ℕ}

theorem signs_deg (a b : Pol) (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) (i : Fin 4) :
    (signs a b i).natDegree ≤ D := by
  fin_cases i
  · exact natDegree_add_le_of_degree_le ha hb
  · exact (natDegree_sub_le ..).trans (max_le ha hb)
  · exact (natDegree_sub_le ..).trans (max_le hb ha)
  · exact (natDegree_sub_le ..).trans (max_le (by simpa) hb)

theorem readings (x : Node) (a b : Pol) :
    read D x ∘ signs a b = signs (read D x a) (read D x b) := by
  funext i;fin_cases i <;> cases x <;> simp [read,signs]

theorem product_bad (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l)
    (du : u.natDegree ≤ s) (dv : v.natDegree ≤ s)
    (np : four p q ≠ 0) (nu : four u v ≠ 0) (T : Finset Node)
    (cover : ∀ x ∈ T,hit l p q x ∨ hit s u v x) : ¬ Works (l+s) T := by
  have prod (a b : Pol) (da : a.natDegree ≤ l) (db : b.natDegree ≤ s) :
      (a*b).natDegree ≤ l+s := (natDegree_mul_le ..).trans (Nat.add_le_add da db)
  have z := prod p u dp du
  have h := prod q v dq dv
  have k := prod q u dq du
  have w := prod p v dp dv
  rw [mul_comm q v] at h
  rw [mul_comm q u] at k
  intro ok
  apply unequal p q u v np nu
  apply ok
  · exact signs_deg _ _ (natDegree_add_le_of_degree_le z h) ((natDegree_sub_le ..).trans (max_le k w))
  · exact signs_deg _ _ ((natDegree_sub_le ..).trans (max_le h z)) (natDegree_add_le_of_degree_le k w)
  intro x hx
  have t := when_hit (read l x p) (read l x q) (read s x u) (read s x v) (cover x hx)
  unfold lhs rhs at t ⊢
  rw [readings,readings]
  cases x with
  | some y => simpa only [read,eval_add,eval_sub,eval_mul] using t
  | none =>
    have i : (v*q).coeff (l+s) = v.coeff s*q.coeff l := by
      rw [add_comm];exact coeff_mul_add_eq_of_natDegree_le dv dq
    have j : (u*q).coeff (l+s) = u.coeff s*q.coeff l := by
      rw [add_comm];exact coeff_mul_add_eq_of_natDegree_le du dq
    simp only [read,coeff_add,coeff_sub,i,j,coeff_mul_add_eq_of_natDegree_le dp du,
      coeff_mul_add_eq_of_natDegree_le dp dv]
    exact t

theorem unstoppable (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l)
    (np : four p q ≠ 0) (T : Finset Node) (cover : ∀ x ∈ T,hit l p q x)
    (hs : 1 ≤ s) (S : Finset Node) (size : S.card ≤ 2*s+1) : ¬ Works (l+s) (T ∪ S) := by
  obtain ⟨u,v,du,dv,nu,k⟩ := fill hs S size
  exact product_bad dp dq du dv np nu _ (fun x hx => (mem_union.mp hx).imp (cover x) (k x))

theorem full_bad (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ D)
    (np : four p q ≠ 0) (T : Finset Node) (cover : ∀ x ∈ T,hit D p q x) : ¬ Works D T := by
  exact product_bad (s:=0) dp dq (u:=C 1) (v:=C 2) (by simp) (by simp) np
    (by intro e;have h := congrArg (eval 0) e;norm_num [four] at h)
    T (fun x hx => Or.inl (cover x hx))
end Cyclic122
#print axioms Cyclic122.product_bad
#print axioms Cyclic122.unstoppable
#print axioms Cyclic122.full_bad

import Check119.M122PreTurn
import Check119.M122PreCount
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {D : ℕ} {A B : Idx → K[X]}

theorem choose_nat (p : K[X]) (nz : p ≠ 0) : ∃ m : ℕ, p.eval (m:K) ≠ 0 := by
  have inf : (Set.range (Nat.cast : ℕ → K)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨x,⟨m,rfl⟩,hx⟩ := inf.exists_notMem_finset p.roots.toFinset
  exact ⟨m,fun e => hx (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr e))⟩

theorem nonzero (hd : 2 ≤ D) {x : Fin (3*D+1) → K} (ix : AlgebraicIndependent ℚ x)
    (nd : ∀ i,(A i).natDegree ≤ D) (md : ∀ i,(B i).natDegree ≤ D)
    (prod : ∏ i,A i=∏ j,B j) (nz : ∏ i,A i ≠ 0)
    (s : ∑ i, sqs A i = ∑ i, sqs B i) (zeros : ∀ i,(diff A B).eval (x i) = 0) :
    diff A B = 0 := by
  by_contra bad
  obtain ⟨m,mm⟩ := choose_nat _ nz
  have mb : (∏ i,B i).eval (m:K) ≠ 0 := prod ▸ mm
  rw [eval_prod] at mm mb
  let U := turn D (m:K) ∘ A
  let V := turn D (m:K) ∘ B
  have u (i) : (U i).natDegree = D :=
    turn_full (nd i) (prod_ne_zero_iff.mp mm _ (mem_univ _))
  have v (i) : (V i).natDegree = D :=
    turn_full (md i) (prod_ne_zero_iff.mp mb _ (mem_univ _))
  have un : ∏ i, U i ≠ 0 := prod_ne_zero_iff.mpr fun i _ h => by
    have := u i
    rw [h,natDegree_zero] at this
    omega
  have ep : ∏ i,U i = ∏ i,V i :=
    (turn_prod (m:K) nd).symm.trans ((congrArg (turn (D+(D+D)) (m:K)) prod).trans
      (turn_prod (m:K) md))
  have es : ∑ i,sqs U i = ∑ i,sqs V i :=
    (turn_sums (m:K) nd).symm.trans ((congrArg (turn (D+D) (m:K)) s).trans
      (turn_sums (m:K) md))
  have f : diff U V = turn ((D+D)+(D+D)) (m:K) (diff A B) := by
    rw [diff,diff,delta,delta,turn_sub,turn_pair _ nd,turn_pair _ md]
  have bad' : diff U V ≠ 0 := by
    rw [f,turn,Ne,reflect_eq_zero_iff,comp_X_add_C_eq_zero_iff]
    exact bad
  obtain ⟨e,a,b,h,z,P,dp⟩ := prepare ep un u v es bad'
  apply turn_block P hd ix m
  intro i
  obtain ⟨d,t⟩ := prescribed ix (fun _ => 1)
  have ne : x i - m ≠ 0 := sub_ne_zero.mpr (fun z => by
    have := t i
    rw [z,d.map_natCast] at this
    exact zero_ne_one this)
  rw [dp,f,eval_mul,turn_zero (diff_degree nd md) (zeros i) ne,mul_zero]
end M122Pre
#print axioms M122Pre.choose_nat
#print axioms M122Pre.nonzero

import Check119.Cyclic122Line
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre M122Jac
open scoped Classical

theorem flat_aux {A B C D : Idx → FF} (σ : Equiv.Perm Idx)
    (g : ∀ i,B i/A i = D (σ i)/C (σ i))
    (n : ∀ i,A i ≠ 0) (k : ∀ i,C i ≠ 0) (off : ∀ i j,A i^2 ≠ C j^2)
    (s : ∑ i,A i ^ 2=∑ i,C i ^ 2) (p : ∑ i,A i*B i=∑ i,C i*D i)
    (t : ∑ i,B i ^ 2=∑ i,D i ^ 2) :
    ∃ c : FF,B=c • A ∧ D=c • C := by
  let z i := B i/A i
  let w i := A i^2-C (σ i)^2
  have l (i) : z i*A i=B i := div_mul_cancel₀ _ (n i)
  have r (i) : z i*C (σ i)=D (σ i) := by rw [show z i=_ from g i,div_mul_cancel₀ _ (k _)]
  have a : ∑ i,w i=0 := by
    unfold w;rw [sum_sub_distrib,Equiv.sum_comp σ (fun i => C i^2),s,sub_self]
  have b : ∑ i,w i*z i=0 := by
    have e (i) : w i*z i = A i*B i-C (σ i)*D (σ i) := by
      rw [←l i,←r i];unfold w;ring
    simp_rw [e]
    rw [sum_sub_distrib,Equiv.sum_comp σ (fun i => C i*D i),p,sub_self]
  have c : ∑ i,w i*z i^2=0 := by
    have e (i) : w i*z i^2 = B i^2-D (σ i)^2 := by
      rw [←l i,←r i];unfold w;ring
    simp_rw [e]
    rw [sum_sub_distrib,Equiv.sum_comp σ (fun i => D i^2),t,sub_self]
  have eq := weighted (fun i => sub_ne_zero.mpr (off i (σ i))) a b c
  refine ⟨z 0,funext (fun i => ?_),funext (fun j => ?_)⟩
  · exact (l i).symm.trans (by rw [eq i];rfl)
  obtain ⟨i,rfl⟩ := σ.surjective j
  exact (r i).symm.trans (by rw [eq i];rfl)

theorem flat {a b : Six Pol} (na : U (front a) ≠ 0) (nz : quart a ≠ 0)
    (qa : gram a a=0) (qb : gram b b=0) (ab : gram a b=0)
    (ca : Cyclic122.cubic a=0) (cb : Cyclic122.cubic b=0)
    (sa : gram (normal a) b=0) (sb : gram (normal b) a=0) :
    ∃ t : FF,castV b=t • castV a := by
  have e : pack6 (front a) (back a)=a := by funext i;fin_cases i <;> rfl
  have h := qa
  have p := ca
  have k := nz
  rw [←e,gram_pack,sub_eq_zero] at h
  rw [←e,cubic_pack,sub_eq_zero] at p
  rw [←e,quart_pack] at k
  have c : ∏ i,sqs (front a) i=∏ i,sqs (back a) i := by
    simp only [sqs,prod_pow]
    exact congrArg (fun p : Pol => p^2) p
  have d : ∏ i,sqs (front a) i ≠ 0 := by
    simp only [sqs,prod_pow];exact pow_ne_zero _ na
  have w := no_common c d h k
  have l (i) : front (castV a) i ≠ 0 := by
    have t := prod_ne_zero_iff.mp (show ∏ i,front a i ≠ 0 from na) i (mem_univ _)
    rw [show front (castV a) i=algebraMap Pol FF (front a i) by fin_cases i <;> rfl]
    exact fun u => t (IsFractionRing.injective Pol FF (u.trans (map_zero _).symm))
  have r (i) : back (castV a) i ≠ 0 := by
    have t := prod_ne_zero_iff.mp (show ∏ i,back a i ≠ 0 from (show U (back a) ≠ 0 from p ▸ na)) i (mem_univ _)
    rw [show back (castV a) i=algebraMap Pol FF (back a i) by fin_cases i <;> rfl]
    exact fun u => t (IsFractionRing.injective Pol FF (u.trans (map_zero _).symm))
  have m (i : Fin 6) : castV a i ≠ 0 := by
    fin_cases i
    · exact l 0
    · exact l 1
    · exact l 2
    · exact r 0
    · exact r 1
    · exact r 2
  have o (i j) : front (castV a) i ^ 2 ≠ back (castV a) j ^ 2 := by
    rw [show front (castV a) i=algebraMap Pol FF (front a i) by fin_cases i <;> rfl,
      show back (castV a) j=algebraMap Pol FF (back a j) by fin_cases j <;> rfl,←map_pow,←map_pow]
    exact fun e => w i j (IsFractionRing.injective Pol FF e)
  have castc (v : Six Pol) : Cyclic122.cubic (castV v) = algebraMap Pol FF (Cyclic122.cubic v) := by
    simp [Cyclic122.cubic,castV]
  have castn (v : Six Pol) : normal (castV v)=castV (normal v) := by
    funext i;fin_cases i <;> simp [normal,castV]
  obtain ⟨σ,s⟩ := ratios (A:=castV a) (B:=castV b) (by rw [castc,ca,map_zero])
    (by rw [castn,gram_cast,sa,map_zero]) (by rw [castn,gram_cast,sb,map_zero])
    (by rw [castc,cb,map_zero]) m
  have dots (v t : Six Pol) (eq : gram v t=0) :
      ∑ i,front (castV v) i*front (castV t) i=∑ i,back (castV v) i*back (castV t) i := by
    have e : gram (castV v) (castV t)=0 := by rw [gram_cast,eq,map_zero]
    simpa [gram,Idx,front,back,Fin.sum_univ_succ,sub_eq_zero,add_assoc] using e
  obtain ⟨t,f,g⟩ := flat_aux σ s l r o (by simpa [sq] using dots _ _ qa) (dots _ _ ab)
    (by simpa [sq] using dots _ _ qb)
  refine ⟨t,funext fun i => ?_⟩
  fin_cases i
  · exact congrFun f 0
  · exact congrFun f 1
  · exact congrFun f 2
  · exact congrFun g 0
  · exact congrFun g 1
  · exact congrFun g 2
end Cyclic122
#print axioms Cyclic122.flat_aux
#print axioms Cyclic122.flat

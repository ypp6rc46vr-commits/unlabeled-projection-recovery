import Check119.Cyclic122Low
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre
open scoped Classical
variable {d D : ℕ} {a u v : Six Pol}
theorem gram_single (a : Six Pol) (i : Fin 6) :
    ∃ x : Six Pol,Bound x 0 ∧ gram a x=a i := by
  fin_cases i
  · exact ⟨Pi.single 0 1,by simp [Bound,Pi.single_apply,apply_ite],by simp [gram]⟩
  · exact ⟨Pi.single 1 1,by simp [Bound,Pi.single_apply,apply_ite],by simp [gram]⟩
  · exact ⟨Pi.single 2 1,by simp [Bound,Pi.single_apply,apply_ite],by simp [gram]⟩
  · exact ⟨Pi.single 3 (-1),by simp [Bound,Pi.single_apply,apply_ite],by simp [gram]⟩
  · exact ⟨Pi.single 4 (-1),by simp [Bound,Pi.single_apply,apply_ite],by simp [gram]⟩
  · exact ⟨Pi.single 5 (-1),by simp [Bound,Pi.single_apply,apply_ite],by simp [gram]⟩

theorem split_content (n : a ≠ 0) :
    ∃ (p : Pol) (b u : Six Pol),p ≠ 0 ∧ a=p • b ∧ gram b u=1 := by
  let I : Ideal Pol := span Pol (Set.range a)
  let p := IsPrincipal.generator I
  have div (i) : p ∣ a i := (IsPrincipal.mem_iff_generator_dvd I).mp
    (subset_span (Set.mem_range_self i))
  choose b z using div
  have e : a=p • b := funext z
  have np : p ≠ 0 := by intro h;exact n (by rw [e,h,zero_smul])
  obtain ⟨t,g⟩ := (mem_span_range_iff_exists_fun Pol).mp
    (show p ∈ span Pol (Set.range a) from IsPrincipal.generator_mem I)
  let u : Six Pol := ![t 0,t 1,t 2,-t 3,-t 4,-t 5]
  refine ⟨p,b,u,np,e,mul_left_cancel₀ np ?_⟩
  rw [mul_one,←smul_l,←e]
  rw [←g]
  simp [gram,u,Fin.sum_univ_succ];ring

theorem reduce_degree {p : Pol} (b : Bound (p • a) D) (h : gram a u=1) (np : p≠0) :
    ∃ d,d+p.natDegree ≤ D ∧ Bound a d ∧ ∃ x,Bound x 0 ∧ gram a x≠0 ∧ (gram a x).natDegree=d := by
  have n : a ≠ 0 := by intro e;simp [e,gram] at h
  obtain ⟨i,w⟩ := Function.ne_iff.mp n
  let S := univ.filter (fun i => a i≠0)
  obtain ⟨k,hk,z⟩ := S.exists_max_image (fun i => (a i).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,w⟩⟩
  obtain ⟨x,dx,e⟩ := gram_single a k
  have t := (mem_filter.mp hk).2
  have l : (p*a k).natDegree ≤ D := b k
  rw [natDegree_mul np t] at l
  refine ⟨_,by rw [add_comm];exact l,?_,x,dx,e.symm ▸ t,by rw [e]⟩
  intro j
  by_cases g : a j=0
  · simp [g]
  exact z j (mem_filter.mpr ⟨mem_univ _,g⟩)

theorem scale6 (p : Pol) (b : Six Pol) :
    gram (p • b) (p • b)=p^2*gram b b ∧ cubic (p • b)=p^3*cubic b ∧
    quart (p • b)=p^4*quart b ∧ U (front (p • b))=p^3*U (front b) := by
  simp [gram,cubic,quart,normal,U,front,M122Jac.Idx,Fin.prod_univ_succ];constructor
  · ring
  constructor
  · ring
  constructor <;> ring
end Cyclic122
#print axioms Cyclic122.split_content
#print axioms Cyclic122.reduce_degree
#print axioms Cyclic122.scale6

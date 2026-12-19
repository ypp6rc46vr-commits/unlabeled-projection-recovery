import Check119.Cyclic122Two
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
abbrev Node := Option ℝ
def read (s : ℕ) (x : Node) (f : Pol) : ℝ :=
  match x with
  | some y => eval y f
  | none => f.coeff s

def paint {R : Type} [CommRing R] (a b : R) := a*b*(a-b)*(a+b)
def hit (s : ℕ) (p q : Pol) (x : Node) := paint (read s x p) (read s x q) = 0
def nodeprod (S : Finset ℝ) : Pol := ∏ x ∈ S,(X-C x)
theorem nodeprod_deg (S : Finset ℝ) : (nodeprod S).natDegree=S.card := by
  simp [nodeprod]
theorem nodeprod_eval {S : Finset ℝ} {x : ℝ} : eval x (nodeprod S)=0 ↔ x ∈ S := by
  simp [nodeprod,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem fill_aux {s : ℕ} (hs : 1 ≤ s) (Q : Finset ℝ) (q : Q.card = 2*s) (z : Node) :
    ∃ u v : Pol,u.natDegree ≤ s ∧ v.natDegree ≤ s ∧ four u v ≠ 0 ∧
      hit s u v z ∧ ∀ x ∈ Q,hit s u v (some x) := by
  obtain ⟨A,hA,a⟩ := exists_subset_card_eq (show s ≤ Q.card by omega)
  let B := Q \ A
  have b : B.card=s := by unfold B;rw [card_sdiff_of_subset hA];omega
  let p := nodeprod A
  let t := nodeprod B
  have dp : p.natDegree=s := (nodeprod_deg _).trans a
  have dt : t.natDegree=s := (nodeprod_deg _).trans b
  have pick : ∃ c : ℝ,c ≠ 0 ∧ hit s p (t*C c) z := by
    cases z with
    | none =>
      have m : p.Monic := monic_prod_X_sub_C id A
      have n : t.Monic := monic_prod_X_sub_C id B
      have a : p.coeff s=1 := by rw [←dp,m.coeff_natDegree]
      have b : t.coeff s=1 := by rw [←dt,n.coeff_natDegree]
      exact ⟨1,one_ne_zero,by simp [hit,paint,read,a,b]⟩
    | some x =>
      by_cases h : eval x p=0
      · exact ⟨1,one_ne_zero,by simp [hit,read,paint,h]⟩
      by_cases k : eval x t=0
      · exact ⟨1,one_ne_zero,by simp [hit,read,paint,k]⟩
      exact ⟨_,div_ne_zero h k,by simp [hit,read,paint,mul_div_cancel₀ _ k]⟩
  obtain ⟨c,nc,hz⟩ := pick
  have d : (t*C c).natDegree=s := (natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr nc) t).trans dt
  have np : p ≠ 0 := fun e => by rw [e,natDegree_zero] at dp;omega
  have nt : t*C c ≠ 0 := fun e => by rw [e,natDegree_zero] at d;omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  have r : eval x p=0 := nodeprod_eval.mpr hx
  have w : eval x (t*C c) ≠ 0 := by
    rw [eval_mul,eval_C]
    exact mul_ne_zero (fun e => (mem_sdiff.mp (nodeprod_eval.mp e)).2 hx) nc
  have ne : p-t*C c ≠ 0 := fun e => w (by rw [←sub_eq_zero.mp e,r])
  have ns : p+t*C c ≠ 0 := by
    intro e
    have f := congrArg (eval x) e
    rw [eval_add,r,zero_add,eval_zero] at f;exact w f
  refine ⟨p,t*C c,dp.le,d.le,mul_ne_zero (mul_ne_zero (mul_ne_zero np nt) ne) ns,hz,?_⟩
  intro y hy
  by_cases h : y ∈ A
  · have e : eval y p=0 := nodeprod_eval.mpr h
    simp [hit,read,paint,e]
  have e : eval y t=0 := nodeprod_eval.mpr (mem_sdiff.mpr ⟨hy,h⟩)
  simp [hit,read,paint,e]

theorem fill {s : ℕ} (hs : 1 ≤ s) (S : Finset Node) (size : S.card ≤ 2*s+1) :
    ∃ u v : Pol,u.natDegree ≤ s ∧ v.natDegree ≤ s ∧ four u v ≠ 0 ∧ ∀ z ∈ S,hit s u v z := by
  have pick : ∃ z : Node,none ∉ S.erase z ∧ (S.erase z).card ≤ 2*s := by
    by_cases k : none ∈ S
    · exact ⟨none,notMem_erase _ _,by rw [card_erase_of_mem k];omega⟩
    by_cases n : S.Nonempty
    · obtain ⟨z,hz⟩ := n
      exact ⟨z,fun e => k (mem_erase.mp e).2,by rw [card_erase_of_mem hz];omega⟩
    exact ⟨none,notMem_erase _ _,by simp [not_nonempty_iff_eq_empty.mp n]⟩
  obtain ⟨z,n,h⟩ := pick
  let R := (S.erase z).image (fun x => x.getD 0)
  have m : R.card ≤ 2*s := card_image_le.trans h
  obtain ⟨T,dis,k⟩ := samples R (2*s-R.card)
  obtain ⟨u,v,du,dv,b,hz,ht⟩ := fill_aux hs (R ∪ T) (by rw [card_union_of_disjoint dis,k];omega) z
  refine ⟨u,v,du,dv,b,?_⟩
  intro x hx
  by_cases w : x=z
  · exact w.symm ▸ hz
  have e := mem_erase.mpr ⟨w,hx⟩
  cases x with
  | none => exact (n e).elim
  | some x => exact ht x (mem_union.mpr (Or.inl (mem_image.mpr ⟨_,e,rfl⟩)))
end Cyclic122
#print axioms Cyclic122.fill_aux
#print axioms Cyclic122.fill

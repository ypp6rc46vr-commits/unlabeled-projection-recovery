import Check119.Cyclic122Two
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical

theorem oscillates (l : ℕ) : ∃ p : Pol,p.natDegree ≤ l ∧
    ∀ i : Fin l,∀ y : ℝ,0 ≤ y → y ≤ 1 →
      ∃ x : ℝ,(i.val:ℝ) < x ∧ x < ↑i.val+1 ∧ eval x p = y := by
  let u := fun i : ℕ => (i:ℝ)
  let f := fun i : ℕ => if i%2=0 then (-1:ℝ) else 2
  let p := Lagrange.interpolate (range (l+1)) u f
  have inj : Set.InjOn u (↑(range (l+1))) := (show Function.Injective u from Nat.cast_injective).injOn
  have e (i : ℕ) (h : i ≤ l) : eval (i:ℝ) p = f i :=
    Lagrange.eval_interpolate_at_node _ inj (mem_range.mpr (by omega))
  have d : p.natDegree ≤ l := by
    by_cases z : p = 0
    · simp [z]
    have t := Lagrange.degree_interpolate_lt f inj
    rw [card_range] at t
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt z).mpr t)
  refine ⟨p,d,fun i y hy uy => ?_⟩
  have a := e i.val i.isLt.le
  have b := e (i.val+1) i.isLt
  push_cast at b
  have c : ContinuousOn (fun x => eval x p) (Set.Icc (i.val:ℝ) (i.val+1)) :=
    p.continuous.continuousOn
  have le : (i.val:ℝ) ≤ i.val+1 := by linarith
  by_cases parity : i.val%2=0
  · simp only [f,if_pos parity,if_neg (show (i.val+1)%2 ≠ 0 by omega)] at a b
    obtain ⟨x,hx,h⟩ := intermediate_value_Ioo le c (show y ∈ Set.Ioo _ _ from
      ⟨show eval (i.val:ℝ) p < y by linarith,show y < eval ((i.val:ℝ)+1) p by linarith⟩)
    exact ⟨x,hx.1,hx.2,h⟩
  simp only [f,if_neg parity,if_pos (show (i.val+1)%2=0 by omega)] at a b
  obtain ⟨x,hx,h⟩ := intermediate_value_Ioo' le c (show y ∈ Set.Ioo _ _ from
    ⟨show eval ((i.val:ℝ)+1) p < y by linarith,show y < eval (i.val:ℝ) p by linarith⟩)
  exact ⟨x,hx.1,hx.2,h⟩

theorem preset_points (l : ℕ) (hl : 0<l) : ∃ p q : Pol,p.natDegree ≤ l ∧ q.natDegree ≤ l ∧
    four p q ≠ 0 ∧ ∃ T : Finset ℝ,T.card=4*l ∧ ∀ x ∈ T,eval x (four p q)=0 := by
  obtain ⟨p,d,h⟩ := oscillates l
  let q := C (2:ℝ)*p-1
  have dq : q.natDegree ≤ l := (natDegree_sub_le ..).trans
    (max_le ((natDegree_mul_le ..).trans (by simpa)) (by simp))
  let y : Fin 4 → ℝ := ![0,1/2,1,1/3]
  have bounds (i) : 0 ≤ y i ∧ y i ≤ 1 := by fin_cases i <;> norm_num [y]
  have inj : Function.Injective y := by
    intro i j;fin_cases i <;> fin_cases j <;> norm_num [y]
  choose x hx using fun i j => h i (y j) (bounds j).1 (bounds j).2
  let z := fun k : Fin l × Fin 4 => x k.1 k.2
  have iz : Function.Injective z := by
    rintro ⟨i,j⟩ ⟨k,t⟩ w
    change x i j = x k t at w
    have a := hx i j
    have b := hx k t
    rw [w] at a
    have it := inj (a.2.2.symm.trans b.2.2)
    have lt : (i.val:ℝ) < k.val+1 := a.1.trans b.2.1
    have gt : (k.val:ℝ) < i.val+1 := b.1.trans a.2.1
    norm_cast at lt gt
    exact Prod.ext (show i=k from Fin.ext (by omega)) it
  obtain ⟨a,_,_,ha⟩ := h ⟨0,hl⟩ (1/4) (by norm_num) (by norm_num)
  have nz : four p q ≠ 0 := by
    intro eq
    have w := congrArg (eval a) eq
    norm_num [four,q,ha] at w
  refine ⟨p,q,d,dq,nz,univ.image z,?_,?_⟩
  · rw [card_image_of_injective _ iz,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
  intro a ha
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ha
  simp only [four,q,z,eval_mul,eval_add,eval_sub,eval_C,eval_one,(hx i j).2.2]
  fin_cases j <;> norm_num [y]
end Cyclic122
#print axioms Cyclic122.oscillates
#print axioms Cyclic122.preset_points

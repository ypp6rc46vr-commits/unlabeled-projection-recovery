import Check119.Q122Quad
namespace Q122
open Cube122 Tri119 Finset
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

def coeff (x : Space d) (p : Pairs d) : ℝ :=
  x p.val.1 * x p.val.2 + if p.val.1 < p.val.2 then x p.val.2 * x p.val.1 else 0

theorem expand (w x : Space d) :
    (pairing d w x)^2 = ∑ p : Pairs d,w p.val.1*w p.val.2 * coeff x p := by
  let t := fun p : Fin d × Fin d => (w p.1*x p.1)*(w p.2*x p.2)
  have eq : (pairing d w x)^2 = ∑ p, t p := by
    change (∑ i,w i*x i)^2 = _
    simp only [sq,sum_mul,mul_sum,t,Fintype.sum_prod_type]
    exact sum_comm
  have a := (Equiv.prodComm (Fin d) (Fin d)).sum_comp (fun p => if p.2 < p.1 then t p else 0)
  rw [eq,←sum_filter_add_sum_filter_not univ (fun p => p.1 ≤ p.2),sum_filter,sum_filter]
  simp only [not_le]
  rw [←a,←sum_add_distrib]
  let g := fun p : Fin d × Fin d => w p.1*w p.2 *
    (x p.1*x p.2 + if p.1 < p.2 then x p.2*x p.1 else 0)
  have e := sum_subtype (univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2))
    (F:=inferInstance) (p:=fun p => p.1 ≤ p.2) (by simp) g
  rw [sum_filter] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [g,t,Equiv.prodComm_apply,Prod.swap_prod_mk]
  split_ifs <;> first | ring1 | omega

theorem moments (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (hd : d=3 ∨ d=4) (m : Fintype.card I = 3*d-2) (X Y : S → Space d)
    (σ : I → Equiv.Perm S) (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i) :
    ∀ w : Space d,(∑ a,(pairing d w (X a))^2) = ∑ a,(pairing d w (Y a))^2 := by
  have sz : Fintype.card (Pairs d) ≤ Fintype.card I := by
    rw [m]
    rcases hd with rfl|rfl <;> decide
  let f := fun p => ∑ a, (coeff (X a) p - coeff (Y a) p)
  have e (w : Space d) :
      (∑ a,(pairing d w (X a))^2) - (∑ a,(pairing d w (Y a))^2) =
      ∑ p : Pairs d,w p.val.1*w p.val.2*f p := by
    simp only [expand,f,mul_sum,mul_sub,sum_sub_distrib]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun a p => w p.val.1*w p.val.2*coeff (X a) p),
      sum_comm (s:=univ) (t:=univ) (f:=fun a p => w p.val.1*w p.val.2*coeff (Y a) p)]
  have z := quad v hv sz f (by
    intro i
    let w : Space d := fun j => v (i,j)
    rw [←show (∑ a,(pairing d w (X a))^2) - (∑ a,(pairing d w (Y a))^2) =
      ∑ p : Pairs d,v (i,p.val.1)*v (i,p.val.2)*f p from e w,sub_eq_zero]
    have a (k) : pairing d w (X k) = pairing d w (Y (σ i k)) := h i k
    simp_rw [a]
    exact Equiv.sum_comp (σ i) (fun k => (pairing d w (Y k))^2))
  intro w;rw [←sub_eq_zero,e,z];simp
end
end Q122
#print axioms Q122.moments

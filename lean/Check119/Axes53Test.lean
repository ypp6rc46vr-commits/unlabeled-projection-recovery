import Check119.Axes53Grid
import Check119.Box53Main
set_option maxHeartbeats 1900000
namespace AxisThree53
open P50 Finset Submodule Module Direct52
open scoped Classical
variable {d : ℕ} {X Y : Fin 7 → Vec d} {g : Fin 3 → Equiv.Perm (Fin 7)}
variable {α : Type} [Fintype α] [DecidableEq α] {x y : Fin 7 → Fin 3 → α} {e : α → Vec d}

open DirectBox52
omit [Fintype α] in
theorem unit_term (z : Fin 3 → α) (a b c : α) :
    (if z=![a,b,c] then (1:ℝ) else 0) =
    (if z 0=a then 1 else 0)*(if z 1=b then 1 else 0)*(if z 2=c then 1 else 0) := by
  have eq : z=![a,b,c] ↔ z 0=a ∧ z 1=b ∧ z 2=c := by
    constructor
    · intro t;rw [t];exact ⟨rfl,rfl,rfl⟩
    rintro ⟨x,y,w⟩;funext i;fin_cases i
    · exact x
    · exact y
    exact w
  rw [if_congr eq rfl rfl]
  split_ifs <;> simp_all

theorem evaluate (o a : Fin 3 → α) (e : α → Vec d) (p : Vec d →ₗ[ℝ] Vec d) (f : Vec d → ℝ) :
    (∑ z,(box o a z:ℝ) * f (p (decode (fun _ => e) z - decode (fun _ => e) o))) =
      Box53.alt f (fun i => p (e (a i)-e (o i))) := by
  let w := fun z : Fin 3 → α => f (p (decode (fun _ => e) z - decode (fun _ => e) o))
  let r := fun (a b c : α) (z : Fin 3 → α) => (if z=![a,b,c] then (1:ℝ) else 0)*w z
  have q (a b c : α) : ∑ z,r a b c z=f (p ((e a+e b+e c)-decode (fun _ => e) o)) := by
    have u : ∑ z,r a b c z=w ![a,b,c] := by simp [r,ite_mul]
    rw [u];unfold w;rw [decode,Fin.sum_univ_three];rfl
  have h (z) : (box o a z:ℝ) * w z =
      r (o 0) (o 1) (o 2) z - r (a 0) (o 1) (o 2) z - r (o 0) (a 1) (o 2) z - r (o 0) (o 1) (a 2) z
      + r (a 0) (a 1) (o 2) z + r (a 0) (o 1) (a 2) z + r (o 0) (a 1) (a 2) z - r (a 0) (a 1) (a 2) z := by
    simp only [box,Fin.prod_univ_three,Int.cast_mul,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,r,unit_term]
    ring
  change (∑ z,(box o a z:ℝ)*w z) = _
  simp only [h,sum_sub_distrib,sum_add_distrib,q]
  simp only [Box53.alt,decode,Fin.sum_univ_three,map_sub,map_add]
  simp only [sub_eq_add_neg]; abel_nf

theorem transport (w : Grid X Y g α e x y) (o a b : Fin 3 → α) (s : ℤ) (ns : s.natAbs=1)
    (rep : ∀ z,weight x y z=s*(box o a z-box o b z))
    (p : Vec d →ₗ[ℝ] Vec d) (t : Equiv.Perm (Fin 7)) (pt : ∀ i,p (X i-Y (t i))=0)
    (f : Vec d → ℝ) :
    Box53.alt f (fun i => p (e (a i)-e (o i)))=Box53.alt f (fun i => p (e (b i)-e (o i))) := by
  let q := fun z : Fin 3 → α => f (p (decode (fun _ => e) z-decode (fun _ => e) o))
  have z : (∑ z,(weight x y z:ℝ)*q z)=0 := by
    simp only [weight,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,total_test,sub_eq_zero]
    apply Fintype.sum_equiv t
    intro i
    have u := pt i
    rw [w.rep,map_sub,sub_eq_zero] at u
    simp only [q,map_sub,u]
  have nn : (s:ℝ) ≠ 0 := by exact_mod_cast (show s≠0 by omega)
  simp only [rep,Int.cast_mul,Int.cast_sub,mul_assoc,sub_mul,←mul_sum,sum_sub_distrib] at z
  rw [←evaluate,←evaluate]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nn)
end AxisThree53

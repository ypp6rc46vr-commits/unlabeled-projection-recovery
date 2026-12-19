import Check119.Cyclic122Flat
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre
open scoped Classical
variable {d i j : ℕ} {F T : Finset ℝ} {σ : Matching} {a u v w : Six Pol} {p q : Pol}

theorem ndeg (h : Bound w j) : Bound (normal w) (j+j) := by
  have t (k l) : (w k*w l).natDegree ≤ j+j :=
    (natDegree_mul_le ..).trans (Nat.add_le_add (h k) (h l))
  intro i;fin_cases i <;> exact t _ _

theorem cdeg (h : Bound w j) : (cubic w).natDegree ≤ j+j+j := by
  have t (k l m) : (w k*w l*w m).natDegree ≤ j+j+j :=
    (natDegree_mul_le ..).trans (Nat.add_le_add
      ((natDegree_mul_le ..).trans (Nat.add_le_add (h k) (h l))) (h m))
  exact (natDegree_sub_le ..).trans (max_le (t _ _ _) (t _ _ _))

theorem mixed_dvd (h : Scene d F T σ a u) (m : w ∈ tangent a F σ) :
    nodeprod F ∣ gram (normal w) a := by
  have b : a ∈ tangent a F σ := ⟨h.norm,by rw [normal_gram,h.prod,mul_zero],h.fixed⟩
  have k := cubic_dvd (add_mem b m)
  have e := cubic_change a w 1 1
  simp only [one_smul,one_pow,one_mul,h.prod,m.2.1,zero_add] at e
  rw [e] at k
  exact (dvd_add_left (cubic_dvd m)).mp k

theorem slot (h : Scene d F T σ a u) (n : U (front a) ≠ 0)
    (eq : a=p • v+q • w) (np : p≠0) (top : d ≤ p.natDegree+i)
    (dw : Bound w j) (jw : j ≤ d) (mv : v ∈ tangent a F σ) (mw : w ∈ tangent a F σ)
    (t : gram w w=0) (off : ¬ ∃ c : FF,castV w=c • castV a) :
    d+F.card ≤ 2*(i+j) := by
  let b := (gram v u) • w + (-gram w u) • v
  let s := gram w u
  have be : w=s • a+p • b := by
    have e : p*gram v u+q*gram w u=1 := by rw [←smul_l,←smul_l,←add_l,←eq,h.unit]
    calc
      w = (p*gram v u+q*gram w u) • w := by rw [e,one_smul]
      _ = _ := by
        rw [eq];unfold s b;funext k;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have m : b ∈ tangent a F σ :=
    add_mem ((tangent a F σ).smul_mem _ mw) ((tangent a F σ).smul_mem _ mv)
  have e : gram (normal w) a=p^2*gram (normal b) a := by
    rw [be,mixed_change,h.prod,m.2.1];ring
  by_cases z : gram (normal b) a=0
  · have d' : cubic w=p^3*cubic b := by rw [be,cubic_change,h.prod,m.2.1,z];ring
    have k : cubic w ≠ 0 := fun g => off (flat n h.nz h.norm t mw.1 h.prod g mw.2.1
      (by rw [e,z,mul_zero]))
    have sub := cdeg dw
    rw [d'] at k sub
    have a := (mul_ne_zero_iff.mp k).2
    have l := natDegree_le_of_dvd (cubic_dvd m) a
    rw [nodeprod_deg] at l
    rw [natDegree_mul (pow_ne_zero _ np) a,natDegree_pow] at sub
    omega
  have sub := gram_degree (ndeg dw) h.degree
  rw [e,natDegree_mul (pow_ne_zero _ np) z,natDegree_pow] at sub
  have l := natDegree_le_of_dvd (mixed_dvd h m) z
  rw [nodeprod_deg] at l
  omega
end Cyclic122
#print axioms Cyclic122.mixed_dvd
#print axioms Cyclic122.slot

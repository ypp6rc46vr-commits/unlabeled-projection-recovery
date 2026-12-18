import Check119.Cyclic122Frame
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset
open scoped Classical
variable {d r : ℕ} {F G T : Finset ℝ} {σ : Matching} {a u : Six Pol}
  {v : B6 r} {ν : Fin r → ℕ}

theorem square_cost {Δ p q : Pol} (nz : Δ ≠ 0) (z : ∀ x ∈ T,eval x Δ=0)
    (eq : Δ*p = -(q^2)) (n : p ≠ 0) (dvd : nodeprod F ^ 2 ∣ p) :
    2*T.card + 2*F.card ≤ Δ.natDegree + p.natDegree := by
  obtain ⟨t,rfl⟩ := dvd
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp n
  have h : nodeprod F ^2 ∣ q^2 := by
    rw [←dvd_neg,←eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  obtain ⟨s,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h
  rw [←mul_left_comm,mul_pow,←mul_neg] at eq
  have m := twice b nz z (mul_left_cancel₀ a eq)
  rw [natDegree_mul a b,natDegree_pow,nodeprod_deg];omega

theorem high4 (h : Scene d F T σ a u) {v : B6 4} {ν : Fin 4 → ℕ}
    (c : Frame d F G σ a v ν) : F.card + G.card ≤ 2*d+2 := by
  obtain ⟨n,g,t⟩ := border_cost h c ((ranks h c).2.2 rfl)
  obtain ⟨q,e⟩ := four_square (v:=v) (normal a) u a h.norm h.unit
    (by rw [normal_gram,h.prod,mul_zero]) (fun i => (c.tan i).1) (fun i => (c.tan i).2.1)
  have b := square_cost h.nz h.roots e n ((pow_dvd_pow _ (by decide : 2 ≤ 4-1)).trans g)
  have l := h.large
  have dt := h.degree4
  have k := c.count
  omega

theorem isotropic (h : Scene d F T σ a u) (c : Frame d F G σ a v ν) (s : ¬Simple v a)
    {x : Six Pol} (b : Bound x d) (m : castV x ∈ space v) : gram x x=0 := by
  obtain ⟨p,t⟩ := second_square c.mem c.perp c.orth h.nzA s m
  have k : algebraMap Pol FF (quart a * gram x x) = -(p^2) := by
    rw [map_mul,quart,←gram_cast,←gram_cast]
    exact t
  obtain ⟨q,g⟩ := integral_square k
  by_contra ne
  have e := twice ne h.nz h.roots g
  have a := h.large
  have u := h.degree4
  have l := gram_degree b b
  omega

theorem totally (h : Scene d F T σ a u) (c : Frame d F G σ a v ν) (s : ¬Simple v a) :
    space v ≤ form.orthogonal (space v) := by
  have t (i) : castV (v i) ∈ space v := subset_span (Set.mem_range_self i)
  have b (i) : Bound (v i) d := fun j => (c.deg i j).trans (c.small i)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply perp_of_gen
  intro j
  rw [gram_cast]
  have m : castV (v j + v i) ∈ space v := by
    rw [show castV (v j+v i) = castV (v j)+castV (v i) by ext;simp [castV]]
    exact add_mem (t j) (t i)
  have e := isotropic (x:=v j+v i) h c s (fun k => natDegree_add_le_of_degree_le (b j k) (b i k)) m
  rw [add_l,add_r,add_r,isotropic h c s (b j) (t j),isotropic h c s (b i) (t i),
    sym (v i) (v j),zero_add,add_zero,←two_mul] at e
  rw [(mul_eq_zero.mp e).resolve_left (by norm_num),map_zero]

theorem high3 (h : Scene d F T σ a u) {v : B6 3} {ν : Fin 3 → ℕ}
    (c : Frame d F G σ a v ν) : F.card + G.card ≤ 2*d+2 := by
  have s : Simple v a := by
    by_contra bad
    have eq := eq_of_le_of_finrank_eq (totally h c bad) (by rw [orth_dim,c.dim])
    have m : castV (normal a) ∈ space v := eq.symm ▸ c.orth
    exact h.nzN (c.orth _ m)
  obtain ⟨n,g,t⟩ := border_cost h c s
  have a := natDegree_le_of_dvd g n
  rw [natDegree_pow,nodeprod_deg] at a
  have l := c.count
  omega

theorem high (h : Scene d F T σ a u) (c : Frame d F G σ a v ν) (p : 3 ≤ r) :
    F.card + G.card ≤ 2*d+2 := by
  have z := (ranks h c).2.1
  rcases (show r=3 ∨ r=4 by omega) with rfl|rfl
  · exact high3 h c
  exact high4 h c
theorem total_bound (h : Scene d F T σ a u) (c : Frame d F G σ a v ν) :
    G.card ≤ 2*d+2 := by
  by_cases m : 3 ≤ r
  · exact (Nat.le_add_left ..).trans (high h c m)
  have t := c.count
  have k := Nat.mul_le_mul_right (d+1) (show r ≤ 2 by omega)
  omega
end Cyclic122
#print axioms Cyclic122.square_cost
#print axioms Cyclic122.high4
#print axioms Cyclic122.isotropic
#print axioms Cyclic122.high3
#print axioms Cyclic122.high
#print axioms Cyclic122.total_bound

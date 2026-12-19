import Check119.Cyclic122Slot
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre
open scoped Classical
variable {d i j : ℕ} {F G T : Finset ℝ} {σ : Matching} {a u v w : Six Pol} {p q : Pol}

theorem different (eq : a=p • v+q • w) (np : p≠0)
    (li : ∀ c e : FF,c • castV v + e • castV w=0 → c=0 ∧ e=0) :
    ¬ ∃ c : FF,castV w=c • castV a := by
  rintro ⟨r,h⟩
  let f := algebraMap Pol FF
  have k : castV a = f p • castV v + f q • castV w := by rw [eq];ext;simp only [castV,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  have e : (-r*f p) • castV v+(1-r*f q) • castV w=0 := by
    rw [neg_mul,neg_smul,sub_smul,one_smul,←smul_smul,←smul_smul]
    have t : castV w = r • f p • castV v+r • f q • castV w := by rw [←smul_add,←k,←h]
    exact by rw [sub_eq_iff_eq_add.mpr t,neg_add_cancel]
  obtain ⟨s,t⟩ := li _ _ e
  have g : f p ≠ 0 := fun h => np (IsFractionRing.injective Pol FF (h.trans (map_zero _).symm))
  have y := neg_eq_zero.mp ((mul_eq_zero.mp s).resolve_right g)
  simp [y] at t

theorem active (h : Scene d F T σ a u) (eq : a=p • v+q • w) (dv : Bound v i) (dw : Bound w j) :
    (p≠0 ∧ d ≤ p.natDegree+i) ∨ (q≠0 ∧ d ≤ q.natDegree+j) := by
  obtain ⟨x,l,n,t⟩ := h.max
  have e : gram a x=p*gram v x+q*gram w x := by rw [eq,add_l,smul_l,smul_l]
  rw [e] at t n
  have y : _ ≤ i := (gram_degree dv l).trans (by omega)
  have z : _ ≤ j := (gram_degree dw l).trans (by omega)
  by_cases b : p=0
  · rw [b,zero_mul,zero_add] at t n
    exact Or.inr ⟨(mul_ne_zero_iff.mp n).1, t.symm.le.trans
      ((natDegree_mul_le ..).trans (Nat.add_le_add_left z _))⟩
  by_cases c : q=0
  · rw [c,zero_mul,add_zero] at t
    exact Or.inl ⟨b,t.symm.le.trans ((natDegree_mul_le ..).trans (Nat.add_le_add_left y _))⟩
  have k := t.symm.le.trans (natDegree_add_le ..)
  rcases le_max_iff.mp k with s|s
  · exact Or.inl ⟨b,s.trans ((natDegree_mul_le ..).trans (Nat.add_le_add_left y _))⟩
  exact Or.inr ⟨c,s.trans ((natDegree_mul_le ..).trans (Nat.add_le_add_left z _))⟩

theorem low2 (h : Scene d F T σ a u) {v : B6 2} {ν : Fin 2 → ℕ}
    (c : Frame d F G σ a v ν) (n : U (front a) ≠ 0) :
    F.card+G.card+G.card ≤ 3*d+2 := by
  have co := c.count
  rw [Fin.sum_univ_two] at co
  by_cases s : Simple v a
  · obtain ⟨z,g,t⟩ := border_cost h c s
    have b := natDegree_le_of_dvd g z
    rw [natDegree_pow,nodeprod_deg] at b
    rw [Fin.sum_univ_two] at t
    omega
  have z (i) : gram (v i) (v i)=0 := isotropic (x:=v i) h c s
    (fun j => (c.deg i j).trans (c.small i)) (subset_span (Set.mem_range_self i))
  obtain ⟨p,e⟩ := (mem_span_range_iff_exists_fun Pol).mp c.inside
  rw [Fin.sum_univ_two] at e
  have li (k t : FF) (eq : k • castV (v 0) + t • castV (v 1)=0) : k=0 ∧ t=0 := by
    have a : ∑ i, (![k,t] i) • castV (v i)=0 := by rw [Fin.sum_univ_two];exact eq
    have y := Fintype.linearIndependent_iff.mp c.li ![k,t] a
    exact ⟨y 0,y 1⟩
  rcases active h e.symm (c.deg 0) (c.deg 1) with ⟨x,y⟩|⟨x,y⟩
  · have b := slot h n e.symm x y (c.deg 1) (c.small 1) (c.tan 0) (c.tan 1)
      (z 1) (different e.symm x li)
    omega
  rw [add_comm] at e
  have b := slot h n e.symm x y (c.deg 0) (c.small 0) (c.tan 1) (c.tan 0)
    (z 0) (different e.symm x (fun u v t => (li v u ((add_comm ..).trans t)).symm))
  omega

theorem low1 (h : Scene d F T σ a u) {v : B6 1} {ν : Fin 1 → ℕ}
    (c : Frame d F G σ a v ν) : G.card=0 := by
  have p : span FF {castV a} ≤ space v ⊓ form.orthogonal (space v) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨c.mem,c.perp⟩
  have s : Simple v a := by
    apply Eq.symm
    apply eq_of_le_of_finrank_le p
    rw [finrank_span_singleton h.nzA]
    exact (finrank_mono inf_le_left).trans_eq c.dim
  obtain ⟨_,_,z⟩ := border_cost h c s
  have k := c.count
  omega

theorem noncentral (h : Scene d F T σ a u) {r : ℕ} {v : B6 r} {ν : Fin r → ℕ}
    (c : Frame d F G σ a v ν) (n : U (front a) ≠ 0) (hd : 2 ≤ d)
    (size : 3*d+1 ≤ F.card+G.card) :
    G.card=0 ∨ (G.card=1 ∧ F.card=3*d) := by
  have p := (ranks h c).1
  rcases (show r=1 ∨ r=2 ∨ 3≤r by omega) with rfl|rfl|m
  · exact Or.inl (low1 h c)
  · have t := low2 h c n;omega
  have t := high h c m
  omega
end Cyclic122
#print axioms Cyclic122.different
#print axioms Cyclic122.active
#print axioms Cyclic122.low2
#print axioms Cyclic122.low1
#print axioms Cyclic122.noncentral

import Check119.Cyclic122Reduce
import Check119.Cyclic122Dimension
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre M122Jac
open scoped Classical
variable {D k : ℕ} {G T : Finset ℝ} {σ : Matching} {a : Six Pol} {A : Family}

theorem interpolate (m : 3*D+1 ≤ T.card) {p q : Pol}
    (dp : p.natDegree ≤ 3*D) (dq : q.natDegree ≤ 3*D) (z : ∀ x ∈ T,eval x p=eval x q) :
    p=q := by
  by_contra bad
  have t := roots_bound (T:=T) (sub_ne_zero.mpr bad) (fun x h => by rw [eval_sub,z _ h,sub_self])
  have y := (natDegree_sub_le p q).trans (max_le dp dq)
  omega

theorem to_defect (m : 3*D+1 ≤ T.card) (bad : ¬Works D (Affine T)) :
    ∃ (σ : Matching) (a : Six Pol),Defect D T σ a := by
  unfold Works at bad
  push Not at bad
  obtain ⟨p,q,dp,dq,e,ne⟩ := bad
  have per (x : ℝ) : ∃ g : Equiv.Perm Four,x ∈ T → ∀ j,(p j).eval x=(q (g j)).eval x := by
    by_cases h : x ∈ T
    · obtain ⟨g,k⟩ := e (some x) (mem_image_of_mem _ h)
      exact ⟨g,fun _ => k⟩
    exact ⟨1,fun r => (h r).elim⟩
  choose σ u using per
  have obs (x) (h : x ∈ T) := observe (p:=p) (q:=q) x (σ x) (u x h)
  have sum : ∑ i,p i=∑ i,q i := interpolate m
    (natDegree_sum_le_of_forall_le _ _ (fun i _ => (dp i).trans (by omega)))
    (natDegree_sum_le_of_forall_le _ _ (fun i _ => (dq i).trans (by omega))) (fun x h => (obs x h).1)
  have s := interpolate m (S_deg dp) (S_deg dq) (fun x h => (obs x h).2.1)
  have t := interpolate m (U_deg dp) (U_deg dq) (fun x h => (obs x h).2.2.1)
  refine ⟨σ,pack6 (tetra p) (tetra q),?_,by rw [gram_pack,s,sub_self],
    by rw [cubic_pack,t,sub_self],?_,?_,?_⟩
  · intro i;fin_cases i
    · exact tetra_deg dp 0
    · exact tetra_deg dp 1
    · exact tetra_deg dp 2
    · exact tetra_deg dq 0
    · exact tetra_deg dq 1
    · exact tetra_deg dq 2
  · rw [quart_pack];exact fun g => ne (match_all sum s t g)
  · rw [quart_pack];exact fun x h => (obs x h).2.2.2
  intro x h j
  rw [row,pack_front,pack_back,←M122Pre.signs,←M122Pre.signs,centered,centered,
    sum,eval_sub,eval_sub,eval_sub,eval_mul,eval_mul,u _ h j,sub_self]

theorem symmetric_case (h : Defect D T σ a) (n : U (front a)=0) : Packed D (quart a) := by
  have f : pack6 (front a) (back a)=a := by funext i;fin_cases i <;> rfl
  have p := h.prod
  have q := h.norm
  have z := h.nz
  rw [←f,cubic_pack,sub_eq_zero] at p
  rw [←f,gram_pack,sub_eq_zero] at q
  rw [←f,quart_pack] at z ⊢
  exact factor (fun i => by fin_cases i <;> exact h.degree _)
    (fun i => by fin_cases i <;> exact h.degree _) n (p.symm.trans n) q z

theorem necessary (hd : 2 ≤ D) (hk : 1 ≤ k) (m : 3*D+k ≤ T.card)
    (p : Preset A T G) (bad : ¬Works D (Affine T)) :
    T.card+3*G.card ≤ 4*D ∨ Certificate D k (T \ G) ∨ (G.card=1 ∧ T.card=3*D+1) := by
  obtain ⟨σ,a,h⟩ := to_defect (by omega) bad
  by_cases n : U (front a)=0
  · exact (center_cases p hd hk m (symmetric_case h n) h.roots).imp_right Or.inl
  exact (defect_noncentral h hd (by omega) p n).imp_right Or.inr

theorem affine_success (hd : 2 ≤ D) (hk : 1 ≤ k) (ku : k ≤ D) (m : 3*D+k ≤ T.card)
    (p : Preset A T G) (n : T.card-G.card < cutoff D k) : Works D (Affine T) := by
  by_contra bad
  apply range_bound p hk ku m n
  rcases necessary hd hk m p bad with h|h|⟨h,s⟩
  · exact Or.inl h
  · exact Or.inr h
  unfold cutoff lim at n;split at n <;> omega

theorem dimension_upper (hd : 2 ≤ D) (m : 3*D+1 ≤ T.card)
    (f : Free A G) (sub : G ⊆ T) (bad : ¬ Works D (Affine T)) : G.card ≤ 2*D+2 := by
  obtain ⟨_,_,h⟩ := to_defect m bad
  exact defect_rank h hd m f sub
end Cyclic122
#print axioms Cyclic122.to_defect
#print axioms Cyclic122.necessary
#print axioms Cyclic122.affine_success
#print axioms Cyclic122.dimension_upper

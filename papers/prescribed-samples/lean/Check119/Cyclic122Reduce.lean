import Check119.Cyclic122Primitive
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset M122Pre
open scoped Classical
variable {d D : ℕ} {G T : Finset ℝ} {σ : Matching} {a : Six Pol} {A : Family}
structure Defect (D : ℕ) (T : Finset ℝ) (σ : Matching) (a : Six Pol) : Prop where
  degree : Bound a D
  norm : gram a a=0
  prod : cubic a=0
  nz : quart a ≠ 0
  roots : ∀ x ∈ T,eval x (quart a)=0
  rows : ∀ x ∈ T,∀ j,eval x (row σ x a j)=0

theorem reduce (h : Defect D T σ a) (hd : 2 ≤ D) (k : 3*D+1 ≤ T.card) :
    ∃ (d : ℕ) (S : Finset ℝ) (b u : Six Pol),2 ≤ d ∧ d ≤ D ∧ S ⊆ T ∧
      T.card+d ≤ S.card+D ∧ Scene d S S σ b u ∧ (U (front b)=0 → U (front a)=0) := by
  obtain ⟨p,b,u,n,e,t⟩ := split_content (show a ≠ 0 from fun v => h.nz (by simp [v,quart,normal,gram]))
  subst a
  obtain ⟨d,dp,db,top⟩ := reduce_degree h.degree t n
  let S := T.filter (fun x => eval x p≠0)
  have sub : S ⊆ T := filter_subset ..
  have c := roots_bound (T:=T \ S) n (fun x hx => by
    obtain ⟨m,g⟩ := mem_sdiff.mp hx
    exact by_contra fun y => g (mem_filter.mpr ⟨m,y⟩))
  rw [card_sdiff_of_subset sub] at c
  obtain ⟨l,r,s,v⟩ := scale6 p b
  have B : Scene d S S σ b u := by
    refine ⟨by omega,db,top,t,?_,?_,?_,?_,?_⟩
    · exact (mul_eq_zero.mp (l.symm.trans h.norm)).resolve_left (pow_ne_zero _ n)
    · exact (mul_eq_zero.mp (r.symm.trans h.prod)).resolve_left (pow_ne_zero _ n)
    · exact fun z => h.nz (by rw [s,z,mul_zero])
    · intro x hx
      have w := h.roots x (sub hx)
      rw [s,eval_mul,eval_pow] at w
      exact (mul_eq_zero.mp w).resolve_left (pow_ne_zero _ (mem_filter.mp hx).2)
    intro x hx j
    have w := h.rows x (sub hx) j
    rw [row_scale,eval_mul] at w
    exact (mul_eq_zero.mp w).resolve_left (mem_filter.mp hx).2
  have m := (roots_bound B.nz B.roots).trans B.degree4
  exact ⟨d,S,b,u,by omega,by omega,sub,by omega,B,fun z => by rw [v,z,mul_zero]⟩

theorem Scene.shrink {S F : Finset ℝ} {u : Six Pol} (h : Scene d S T σ a u) (i : F ⊆ S) :
    Scene d F T σ a u := {h with fixed := fun x hx => h.fixed x (i hx)}

theorem free_inter {S : Finset ℝ} (f : Free A G) : Free A (G ∩ S) := by
  intro g
  obtain ⟨b,r⟩ := f g
  exact ⟨b,fun _ h => r _ (mem_inter.mp h).1⟩

theorem missing {S : Finset ℝ} (b : S ⊆ T) (g : G ⊆ T) :
    G.card + S.card ≤ (G ∩ S).card + T.card := by
  have h := card_le_card (union_subset g b)
  have z := card_union_add_card_inter G S
  omega

theorem defect_rank (h : Defect D T σ a) (hd : 2 ≤ D) (k : 3*D+1 ≤ T.card)
    (f : Free A G) (g : G ⊆ T) : G.card ≤ 2*D+2 := by
  obtain ⟨d,S,b,u,_,l,s,c,w,_⟩ := reduce h hd k
  have t := w.shrink (empty_subset S)
  obtain ⟨r,v,ν,m⟩ := frame t (free_inter (S:=S) f)
    (fun x hx => w.roots x (mem_inter.mp hx).2) (by simp)
  have e := total_bound t m
  have q := missing s g
  omega

theorem defect_noncentral (h : Defect D T σ a) (hd : 2 ≤ D) (k : 3*D+1 ≤ T.card)
    (p : Preset A T G) (n : U (front a)≠0) :
    T.card+3*G.card ≤ 4*D ∨ (G.card=1 ∧ T.card=3*D+1) := by
  obtain ⟨d,S,b,u,d2,l,s,c,w,y⟩ := reduce h hd k
  have t := w.shrink (show S \ (G ∩ S) ⊆ S from sdiff_subset)
  have e := restrict p s
  obtain ⟨r,v,ν,m⟩ := frame t e.2.1
    (fun x hx => w.roots x (mem_inter.mp hx).2)
    (fun x hx => e.2.2 x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  have L := (roots_bound w.nz w.roots).trans w.degree4
  have q := missing s p.1
  have z := card_sdiff_add_card_eq_card e.1
  have g : (G ∩ S).card ≤ G.card := card_le_card inter_subset_left
  rcases noncentral t m (fun j => n (y j)) d2 (by omega) with h1|⟨h1,h2⟩ <;> omega
end Cyclic122
#print axioms Cyclic122.reduce
#print axioms Cyclic122.defect_rank
#print axioms Cyclic122.defect_noncentral

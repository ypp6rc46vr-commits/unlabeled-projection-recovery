import Check119.Q122CountCancel
namespace Q122Count
open Finset Equiv Tri119
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Fin 4 → Fin d → ℝ} {σ : I → Perm (Fin 4)}

theorem simple (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (off : ∀ a b, X a ≠ Y b) : Function.Injective X := by
  classical
  intro a b e
  by_contra ne
  let S := fun j k => univ.filter (fun i => σ i j = k)
  have q (k) : (S a k).card + (S b k).card ≤ d-1 := by
    have dis : Disjoint (S a k) (S b k) := disjoint_left.mpr fun i x y =>
      ne ((σ i).injective ((mem_filter.mp x).2.trans (mem_filter.mp y).2.symm))
    rw [← card_union_of_disjoint dis]
    apply le_trans _ (capacity hd sp _ _ (off a k))
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with z|z
    · rw [h i a,(mem_filter.mp z).2]
    rw [e,h i b,(mem_filter.mp z).2]
  have t (j) : ∑ k, (S j k).card = 3*d-2 := by
    unfold S
    rw [← card_eq_sum_card_fiberwise (s:=univ) (f:=fun i => σ i j) (t:=univ) (fun i _ => mem_univ _),card_univ,m]
  have r := sum_le_sum (s:=univ) (fun k _ => q k)
  rw [sum_add_distrib,t,t,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at r
  omega

theorem edge (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (off : ∀ a b, X a ≠ Y b) (a b : Fin 4) :
    1 ≤ (univ.filter (fun i => σ i a = b)).card ∧ (univ.filter (fun i => σ i a = b)).card ≤ d-1 := by
  have q (c) : (univ.filter (fun i => σ i a = c)).card ≤ d-1 := by
    apply le_trans _ (capacity hd sp _ _ (off a c))
    exact card_le_card (fun i e => mem_filter.mpr ⟨mem_univ _,by rw [h i a,(mem_filter.mp e).2]⟩)
  refine ⟨?_,q b⟩
  by_contra! s
  have maps (i : I) (_ : i ∈ univ) : σ i a ∈ univ.erase b := by
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro eq
    exact s.not_ge (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
  have z := bins (g:=fun i => σ i a) maps (d-1) (fun c _ => q c)
  rw [card_univ,m,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin] at z
  omega

theorem sumEq (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i) :
    (∑ a, X a) = ∑ b, Y b := by
  have sum (Z : Fin 4 → Fin d → ℝ) (i : I) :
      proj v (∑ a, Z a) i = ∑ a, proj v (Z a) i := by
    simp only [proj,sum_apply,smul_sum]
    rw [sum_comm]
  apply separate sp univ (by rw [card_univ,m];omega)
  intro i _
  rw [sum,sum]
  exact Fintype.sum_equiv (σ i) _ _ (h i)

theorem necessary (v : I × Fin d → ℝ) (X Y : Fin 4 → Fin d → ℝ) (σ : I → Perm (Fin 4))
    (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (bad : ¬ ∃ τ : Perm (Fin 4), ∀ a, X a = Y (τ a)) :
    (∀ a b, X a ≠ Y b) ∧ Function.Injective X ∧ Function.Injective Y ∧
    ((∑ a, X a) = ∑ b, Y b) ∧ ∀ a b,
    1 ≤ (univ.filter (fun i => σ i a = b)).card ∧ (univ.filter (fun i => σ i a = b)).card ≤ d-1 := by
  have ne := noCommon hd m sp h bad
  have sym (i a) : proj v (Y a) i = proj v (X ((σ i).symm a)) i := by
    simpa using (h i ((σ i).symm a)).symm
  exact ⟨ne,simple hd m sp h ne,simple (σ:=fun i => (σ i).symm) hd m sp sym
    (fun a b => (ne b a).symm),sumEq hd m sp h,edge hd m sp h ne⟩
end Q122Count
#print axioms Q122Count.simple
#print axioms Q122Count.edge
#print axioms Q122Count.sumEq
#print axioms Q122Count.necessary

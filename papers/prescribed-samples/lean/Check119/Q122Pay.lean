import Check119.Q122Image
namespace Q122
open Cube122 Module Finset Algebra Tri119
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ} {X Y : S → Space d} {v : I × Fin d → ℝ}
  {σ : I → Equiv.Perm S}

theorem pay (hv : AlgebraicIndependent ℚ v)
    (h : ∀ i a,proj v (X a) i=proj v (Y (σ i a)) i)
    (off : ∀ a b, X a ≠ Y b) {r t : ℕ}
    (field : FieldCost (leftF X Y) (rightF X Y) r t) :
    (∑ i,finrank ℝ (line X Y (σ i))) < r*d+t := by
  obtain ⟨K,le,b,mem⟩ := field
  let F (l : Fin r) (j : Fin d) := (b.repr (col X Y j)) l
  let A (i : I) (a : S) := Y (σ i a) - X a
  let D i a l := rightF X Y (σ i a) (b l) - leftF X Y a (b l)
  have good (i a l) : D i a l ∈ K := K.sub_mem (mem l _).2 (mem l _).1
  have zero (i a) : (∑ j,A i a j*v (i,j))=0 := by
    change (Y (σ i a)-X a) ⬝ᵥ (fun k => v (i,k))=0
    rw [dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (h i a).symm
  have fact (i a j) : A i a j = ∑ l,D i a l * F l j := by
    let g := delta4 (leftF X Y) (rightF X Y) (σ i) a
    have e : g (col X Y j) = A i a j := by
      unfold g delta4;rw [LinearMap.sub_apply,lentry,rentry];rfl
    rw [←e]
    have q := congrArg g (b.sum_repr (col X Y j))
    rw [map_sum] at q
    apply q.symm.trans
    apply sum_congr rfl
    intro l _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  have nz : ∃ l j,F l j ≠ 0 := by
    by_contra! z
    apply off 0 0;funext j
    have u : col X Y j = 0 := by
      apply b.repr.injective
      ext l;rw [map_zero];exact z l j
    rw [←lentry X Y,←rentry X Y,u,map_zero,map_zero]
  have bound := factor_bound v hv A zero K le D good F nz fact
  simp_rw [Matrix.rank_eq_finrank_span_row] at bound
  exact bound

theorem budget (hv : AlgebraicIndependent ℚ v)
    (h : ∀ i a,proj v (X a) i=proj v (Y (σ i a)) i) (off : ∀ a b,X a≠Y b)
    (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (s : Equiv.Perm S) :
    let r := finrank ℝ (Img X Y)
    let k := finrank ℝ (line X Y s)
    r ≤ k+3 ∧ k ≤ 3 ∧ (∑ i,finrank ℝ (line X Y (σ i))) < r*d+price r k := by
  obtain ⟨a,b,c⟩ := centered X Y cx cy
  obtain ⟨w,u,t⟩ := pivots _ _ a b c s rfl (dim X Y s)
  exact ⟨w,u,pay hv h off t⟩
end
end Q122
#print axioms Q122.budget

import Check119.Pencil51Normalize
set_option maxHeartbeats 950000
namespace Pencil51
noncomputable section
open P50 F51Plane Two122 Finset
variable {I : Type} [Fintype I] {V : I × Fin 3 → ℝ} {Z : H → Vec 3} {U : Submodule ℝ (Vec 3)}


open Module Submodule

theorem slopeIndependent (alg : AlgebraicIndependent ℚ V) (m : 7 ≤ Fintype.card I)
    (nz : ∀ j,Z j ≠ 0) (g : I → H) (z : ∀ i,orth V i (Z (g i))=0)
    {u v : Vec 3} {w : Vec 2} (nu : u ≠ 0)
    (r : ∀ j,Ray (Z j) (lin u v (coef w j))) : AlgebraicIndependent ℚ w := by
  by_contra dep
  let K := IntermediateField.adjoin ℚ (Set.range w)
  have tr : Algebra.trdeg ℚ K ≤ (↑(1:ℕ) : Cardinal) := P51.drop w dep (by decide)
  let B := fun l => lin u v (coef w l)
  let A : I → Fin 4 → Vec 3 := fun i _ => B (g i)
  have non (l) : B l ≠ 0 := by
    obtain ⟨_,_,e⟩ := r l
    intro q
    exact nz l (by rw [e,show lin u v (coef w l) = 0 from q,smul_zero])
  have pos (i) : 1 ≤ (Matrix.of (A i)).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have sub : span ℝ {B (g i)} ≤ span ℝ (Set.range (Matrix.of (A i)).row) :=
      span_mono (Set.singleton_subset_iff.mpr ⟨0,rfl⟩)
    rw [←finrank_span_singleton (K:=ℝ) (non (g i))]
    exact Submodule.finrank_mono sub
  have zero (i k) : (∑ l,A i k l * V (i,l))=0 := (rayZero (r (g i))).mp (z i)
  let F : Fin 2 → Vec 3 := ![u,v]
  let D : I → Fin 4 → Vec 2 := fun i _ => coef w (g i)
  have inside (j) (l : Fin 2) : coef w j l ∈ K := by
    have a (i) : w i ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    fin_cases j <;> fin_cases l <;> simp [coef,a]
  have pn : ∃ l k,F l k≠0 := by
    obtain ⟨k,h⟩ := Function.ne_iff.mp nu
    exact ⟨0,k,h⟩
  have fact (i k l) : A i k l = ∑ x,D i k x * F x l := by
    simp [A,B,F,D,lin,Fin.sum_univ_succ]
  have q := Q122.factor_bound V alg A zero K tr D (fun i _ l => inside (g i) l) F pn fact
  have bnd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pos i)
  have lt : Fintype.card I < 7 := by simpa using bnd.trans_lt q
  omega

end
end Pencil51
#print axioms Pencil51.slopeIndependent

import Check119.P50Pencil
namespace P50
open Two122 Module Submodule
variable {d : ℕ} {I : Type} [Fintype I]
theorem five_rays (V : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ V)
    (Z : Fin 5 → Vec d) (nz : ∀ i,Z i≠0) (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2)
    (j : I → Fin 5) (eq : ∀ i,(∑ k,Z (j i) k*V (i,k))=0) :
    Fintype.card I < 2*d+2 := by
  classical
  obtain ⟨u,v,K,n,tr,p⟩ := rays nz le
  choose a b ha hb r using p
  let B := fun l => a l • u+b l • v
  let A : I → Fin 4 → Vec d := fun i _ => B (j i)
  have non (l) : B l ≠ 0 := by
    obtain ⟨_,_,e⟩ := r l
    intro q
    exact nz l (by rw [e,show a l • u+b l • v = 0 from q,smul_zero])
  have pos (i) : 1 ≤ (Matrix.of (A i)).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have sub : span ℝ {B (j i)} ≤ span ℝ (Set.range (Matrix.of (A i)).row) :=
      span_mono (Set.singleton_subset_iff.mpr ⟨0,rfl⟩)
    rw [←finrank_span_singleton (K:=ℝ) (non (j i))]
    exact Submodule.finrank_mono sub
  have zero (i k) : (∑ l,A i k l * V (i,l))=0 := by
    obtain ⟨c,hc,e⟩ := r (j i)
    have h := eq i
    rw [e] at h
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  let F : Fin 2 → Vec d := ![u,v]
  let D : I → Fin 4 → Fin 2 → ℝ := fun i _ => ![a (j i),b (j i)]
  have mem (i k l) : D i k l ∈ K := by
    fin_cases l
    · exact ha _
    exact hb _
  have pn : ∃ l k,F l k≠0 := by
    obtain ⟨k,h⟩ := Function.ne_iff.mp n
    exact ⟨0,k,h⟩
  have fact (i k l) : A i k l = ∑ x,D i k x * F x l := by
    simp [A,B,F,D,Fin.sum_univ_succ]
  have q := Q122.factor_bound V alg A zero K tr D mem F pn fact
  have bnd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pos i)
  simpa using bnd.trans_lt q

theorem exclude_two (V : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ V)
    (X Y : Side 4 d) (off : ∀ a b,X a ≠ Y b) (σ : I → Perm 4)
    (z : ∀ i a,∑ j,diff X Y (σ i) a j*V (i,j)=0)
    (rk : dim X Y ≤ 2) : Fintype.card I < 2*d+2 := by
  have le : span ℝ (Set.range fun j => X 0-Y j) ≤ hull X Y := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact sub_mem (subset_span (Or.inl (Set.mem_range_self _))) (subset_span (Or.inr (Set.mem_range_self _)))
  exact five_rays V alg (fun j => X 0-Y j) (fun j => sub_ne_zero.mpr (off 0 j))
    ((Submodule.finrank_mono le).trans rk) (fun i => σ i 0) (fun i => z i 0)
end P50

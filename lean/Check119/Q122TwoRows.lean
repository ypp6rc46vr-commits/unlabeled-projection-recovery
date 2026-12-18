import Check119.Q122TwoPencil
namespace Two122
open Cube122 Module Submodule
noncomputable section

variable {d : ℕ} {I : Type} [Fintype I] {X Y : S → Space d}
theorem rank_le (h : finrank ℝ (LinearMap.range (pairMap X Y)) ≤ 2) :
    finrank ℝ (span ℝ (Set.range fun i => X 0-Y i)) ≤ 2 := by
  let A : Matrix S (Fin d) ℝ := Matrix.of (fun i => X 0-Y i)
  have k : LinearMap.ker (pairMap X Y) ≤ LinearMap.ker A.mulVecLin := by
    intro z hz
    change (pairMap X Y) z=0 at hz
    have u : z ⬝ᵥ (X 0)=0 := congrFun (congrArg Prod.fst hz) 0
    change A.mulVecLin z=0
    ext i
    have v : z ⬝ᵥ (Y i)=0 := congrFun (congrArg Prod.snd hz) i
    change (X 0-Y i) ⬝ᵥ z=0
    rw [dotProduct_comm,dotProduct_sub,u,v,sub_self]
  have e := Submodule.finrank_mono k
  have q := (pairMap X Y).finrank_range_add_finrank_ker
  have b := A.mulVecLin.finrank_range_add_finrank_ker
  change finrank ℝ (span ℝ (Set.range A.row)) ≤ 2
  rw [←Matrix.rank_eq_finrank_span_row,Matrix.rank]
  linarith! only [q,e,h,b]

theorem one_param {Z : S → Space d} (nz : ∀ i,Z i≠0)
    (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2) :
    ∃ (u v : Space d) (t : ℝ),u≠0 ∧ ∀ i,
      ∃ a b : ℝ,a ∈ IntermediateField.adjoin ℚ (Set.range fun _ : Fin 1 => t) ∧
        b ∈ IntermediateField.adjoin ℚ (Set.range fun _ : Fin 1 => t) ∧ Ray (Z i) (a • u+b • v) := by
  obtain ⟨u,v,t,n,p⟩ := pencil Z nz le
  let K := IntermediateField.adjoin ℚ (Set.range fun _ : Fin 1 => t)
  refine ⟨u,v,t,n,fun i => ?_⟩
  rcases p i with h|h|h|h
  · exact ⟨1,0,K.one_mem,K.zero_mem,by simpa using h⟩
  · exact ⟨0,1,K.zero_mem,K.one_mem,by simpa using h⟩
  · exact ⟨1,1,K.one_mem,K.one_mem,by simpa using h⟩
  exact ⟨1,t,K.one_mem,IntermediateField.subset_adjoin _ _ ⟨0,rfl⟩,by simpa using h⟩

theorem bound (V : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ V)
    (Z : S → Space d) (nz : ∀ i,Z i≠0) (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2)
    (j : I → S) (eq : ∀ i,(∑ k,Z (j i) k*V (i,k))=0) :
    Fintype.card I < 2*d+1 := by
  classical
  obtain ⟨u,v,t,n,p⟩ := one_param nz le
  let K := IntermediateField.adjoin ℚ (Set.range fun _ : Fin 1 => t)
  choose a b ha hb r using p
  let B := fun l => a l • u+b l • v
  let A : I → Fin 4 → Space d := fun i _ => B (j i)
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
  have tr : Algebra.trdeg ℚ K ≤ ((1:ℕ) : Cardinal) := by
    simpa using Q122.trdeg_adjoin ℚ (fun _ : Fin 1 => t)
  let F : Fin 2 → Space d := ![u,v]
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
end
end Two122
#print axioms Two122.rank_le
#print axioms Two122.bound

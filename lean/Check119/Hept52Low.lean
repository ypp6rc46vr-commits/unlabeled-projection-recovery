import Check119.Q122TwoRows
import Check119.P50Match
namespace Hept52
open P50
open Two122 Module Submodule Set
variable {d : ℕ}
theorem twoSpan (Z : Fin 7 → Vec d) (nz : ∀ i,Z i≠0)
    (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2) (b : Fin 7) (nb : ¬ Ray (Z b) (Z 0)) :
    ∀ i,Z i ∈ span ℝ ({Z 0,Z b} : Set (Vec d)) := by
  have lt : span ℝ {Z 0} < span ℝ ({Z 0,Z b} : Set (Vec d)) := by
    refine lt_iff_le_not_ge.mpr ⟨span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)),?_⟩
    intro e
    exact nb ((ray_mem (nz _)).mpr (e (subset_span (by simp))))
  have dim := finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton (nz _)] at dim
  have sub : span ℝ ({Z 0,Z b} : Set (Vec d)) ≤ span ℝ (Set.range Z) :=
    span_mono (Set.insert_subset_iff.mpr ⟨Set.mem_range_self _,Set.singleton_subset_iff.mpr (Set.mem_range_self _)⟩)
  rw [eq_of_le_of_finrank_le sub (by omega)]
  exact fun i => subset_span (Set.mem_range_self _)

theorem rays {Z : Fin 7 → Vec d} (nz : ∀ i,Z i≠0)
    (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2) :
    ∃ (u v : Vec d) (K : IntermediateField ℚ ℝ), u≠0 ∧ Algebra.trdeg ℚ K ≤ ((4:ℕ):Cardinal) ∧
     ∀ i, ∃ a b : ℝ, a ∈ K ∧ b ∈ K ∧ Ray (Z i) (a • u+b • v) := by
  classical
  obtain ⟨L,hL⟩ := Q122.rational_field
  have l : Algebra.trdeg ℚ L ≤ ((4:ℕ):Cardinal) := hL.trans (by norm_num)
  by_cases hb : ∀ i,Ray (Z i) (Z 0)
  · exact ⟨Z 0,Z 0,L,nz _,l,fun i => ⟨1,0,L.one_mem,L.zero_mem,by simpa using hb i⟩⟩
  obtain ⟨b,nb⟩ := not_forall.mp hb
  have cover := twoSpan Z nz le b nb
  by_cases hc : ∀ i,Ray (Z i) (Z 0) ∨ Ray (Z i) (Z b)
  · refine ⟨Z 0,Z b,L,nz _,l,fun i => ?_⟩
    rcases hc i with h|h
    · exact ⟨1,0,L.one_mem,L.zero_mem,by simpa using h⟩
    exact ⟨0,1,L.zero_mem,L.one_mem,by simpa using h⟩
  obtain ⟨c,hc⟩ := not_forall.mp hc
  obtain ⟨ca,cb⟩ := not_or.mp hc
  obtain ⟨a,ha,q⟩ := slope (cover c) ca cb (nz _)
  let v := a • Z b
  let T : Finset (Fin 7) := {0,b,c}
  have tb : (0 : Fin 7)≠b := by rintro rfl;exact nb (refl _)
  have tc : (0 : Fin 7)≠c := by rintro rfl;exact ca (refl _)
  have bc : b≠c := by rintro rfl;exact cb (refl _)
  have size : Fintype.card (↥(Tᶜ) : Type) = 4 := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin];simp [T,tb,tc,bc]
  have aux (i) : ∃ t : ℝ, Ray (Z i) (Z 0) ∨ Ray (Z i) (Z b) ∨ Ray (Z i) (Z 0+t • v) := by
    by_cases e : Ray (Z i) (Z 0)
    · exact ⟨0,Or.inl e⟩
    by_cases f : Ray (Z i) (Z b)
    · exact ⟨0,Or.inr (Or.inl f)⟩
    obtain ⟨w,_,h⟩ := slope (cover i) e f (nz _)
    exact ⟨w/a,Or.inr (Or.inr (by unfold v;rw [smul_smul,div_mul_cancel₀ _ ha];exact h))⟩
  choose t ht using aux
  let y := fun i : ↥(Tᶜ) => t i
  let K := IntermediateField.adjoin ℚ (range y)
  refine ⟨Z 0,v,K,nz _,by simpa only [size] using Q122.trdeg_adjoin ℚ y,fun i => ?_⟩
  by_cases e : Ray (Z i) (Z 0)
  · exact ⟨1,0,K.one_mem,K.zero_mem,by simpa using e⟩
  by_cases f : Ray (Z i) (Z b)
  · obtain ⟨p,hp,w⟩ := f
    refine ⟨0,1,K.zero_mem,K.one_mem,?_⟩
    simp only [zero_smul,zero_add,one_smul]
    exact ⟨p/a,div_ne_zero hp ha,by unfold v;rw [smul_smul,div_mul_cancel₀ _ ha,w]⟩
  by_cases eq : i=c
  · subst i;exact ⟨1,1,K.one_mem,K.one_mem,by simpa [v] using q⟩
  have hi : i ∈ Tᶜ := by
    have u : i≠0 := by rintro rfl;exact e (refl _)
    have w : i≠b := by rintro rfl;exact f (refl _)
    simp [T,u,w,eq]
  exact ⟨1,t i,K.one_mem,IntermediateField.subset_adjoin ℚ _ ⟨⟨i,hi⟩,rfl⟩,
    by simpa using (((ht i).resolve_left e).resolve_left f)⟩
end Hept52

namespace Hept52
open P50
open Two122 Module Submodule
variable {d : ℕ} {I : Type} [Fintype I]
theorem seven_rays (V : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ V)
    (Z : Fin 7 → Vec d) (nz : ∀ i,Z i≠0) (le : finrank ℝ (span ℝ (Set.range Z)) ≤ 2)
    (j : I → Fin 7) (eq : ∀ i,(∑ k,Z (j i) k*V (i,k))=0) :
    Fintype.card I < 2*d+4 := by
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
    (X Y : Side 6 d) (off : ∀ a b,X a ≠ Y b) (σ : I → Perm 6)
    (z : ∀ i a,∑ j,diff X Y (σ i) a j*V (i,j)=0)
    (rk : dim X Y ≤ 2) : Fintype.card I < 2*d+4 := by
  have le : span ℝ (Set.range fun j => X 0-Y j) ≤ hull X Y := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact sub_mem (subset_span (Or.inl (Set.mem_range_self _))) (subset_span (Or.inr (Set.mem_range_self _)))
  exact seven_rays V alg (fun j => X 0-Y j) (fun j => sub_ne_zero.mpr (off 0 j))
    ((Submodule.finrank_mono le).trans rk) (fun i => σ i 0) (fun i => z i 0)
end Hept52

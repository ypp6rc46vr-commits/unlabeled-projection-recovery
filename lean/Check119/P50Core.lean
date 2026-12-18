import Check119.P50Field
namespace P50
open Module Submodule Set Algebra
variable {d : ℕ} {I ι κ : Type} [Fintype I] [Fintype ι] [Fintype κ]
def Bound (v : I × Fin d → ℝ) (S : Set (Vec d)) (t : ℕ) :=
  ∀ (H : Set (Vec d)) (U : I → Set (Vec d)), H ⊆ span ℚ S → (∀ i,U i ⊆ span ℚ S) →
    0 < finrank ℝ (span ℝ H) → (∀ i,∀ x ∈ U i,∑ j,x j*v (i,j)=0) →
    (∑ i,finrank ℝ (span ℝ H ⊓ span ℝ (U i) : Submodule ℝ (Vec d))) <
      d * finrank ℝ (span ℝ H) + t

theorem core (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (f : ι → Vec d) (g : κ → Vec d) :
    let S := range f ∪ range g
    let r := finrank ℝ (span ℝ S)
    let k := finrank ℝ (span ℝ (range f))
    Bound v S (price (Fintype.card ι) (Fintype.card κ) r k) := by
  obtain ⟨K,le,R,fd,ok,m,n⟩ := chart f g
  intro S r k H U h u pos z
  have top : span K S ≤ R := by
    apply span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact m i
    exact n i
  have inside {A : Set (Vec d)} (a : A ⊆ span ℚ S) : span K A ≤ R :=
    (span_le.mpr (a.trans (span_subset_span ℚ K S))).trans top
  have zero (i : I) (x : Vec d) (hx : x ∈ span K (U i)) : ∑ j,x j*v (i,j)=0 := by
    induction hx using Submodule.span_induction with
    | mem a ha => exact z i a ha
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ha,hb,zero_add]
    | smul a b _ hb => simp only [Pi.smul_apply,Algebra.smul_def,mul_assoc,←Finset.mul_sum,hb,mul_zero]
  have eq (A : Set (Vec d)) : realify (span K A) = span ℝ A := span_span_of_tower K ℝ A
  have p := budget v hv K le R ok _ (inside h) (by rw [eq];exact pos)
    (fun i => span K (U i)) (fun i => inside (u i)) zero
  rw [eq H] at p
  refine lt_of_eq_of_lt ?_ p
  apply Finset.sum_congr rfl
  intro i _;rw [eq]

theorem general (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (x : ι → Vec d) :
    let r := finrank ℝ (span ℝ (range x))
    Bound v (range x) (r*(Fintype.card ι-r)) := by
  have empty : range (Empty.elim : Empty → Vec d) = ∅ := by ext a;simp
  have q := core v hv (Empty.elim : Empty → Vec d) x
  dsimp only at q
  rw [empty,empty_union,span_empty,finrank_bot] at q
  simpa [price] using q
end P50

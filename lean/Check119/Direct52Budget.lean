import Check119.Pow50
import Check119.Direct52Separate
import Check119.Q122CountSpark
set_option maxHeartbeats 1200000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}

variable {I : Type} [Fintype I] {a b : Fin q → Vec d} {W : Space d}

theorem large (li : LinearIndependent ℝ (Sum.elim a b)) (h : Balance a b W)
    (none : ¬∃ i,a i ∈ W) : q ≤ finrank ℝ W := by
  have sub : span ℝ (Set.range (Sum.elim a b)) ≤ W ⊔ span ℝ (Set.range a) := by
    apply span_le.mpr
    rintro _ ⟨i|j,rfl⟩
    · exact mem_sup_right (subset_span (Set.mem_range_self i))
    exact h.include_right none j
  have t := finrank_mono sub
  rw [finrank_span_eq_card li,Fintype.card_sum,Fintype.card_fin] at t
  have e := finrank_sup_add_finrank_inf_eq W (span ℝ (Set.range a))
  have w := finrank_range_le_card (R:=ℝ) a
  change finrank ℝ (span ℝ (Set.range a)) ≤ Fintype.card (Fin q) at w
  rw [Fintype.card_fin] at w
  omega

theorem small (li : LinearIndependent ℝ (Sum.elim a b)) (h : Balance a b W)
    (some : ∃ i,a i ∈ W) : 2 ≤ finrank ℝ W := by
  obtain ⟨j,hj⟩ := (h.lift W le_rfl).mp some
  obtain ⟨i,hi⟩ := some
  let f : Bool → Fin q ⊕ Fin q := fun x => if x then Sum.inr j else Sum.inl i
  have inj : Function.Injective f := by intro x y;cases x <;> cases y <;> simp [f]
  have sub : span ℝ (Set.range (Sum.elim a b ∘ f)) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    cases x
    · exact hi
    exact hj
  simpa [finrank_span_eq_card (li.comp f inj)] using finrank_mono sub

theorem budget (hq : 3 ≤ q) (hd : 2 ≤ d) (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (li : LinearIndependent ℝ (Sum.elim a b)) (U : I → Set (Vec d))
    (sub : ∀ i,U i ⊆ span ℚ (Set.range (Sum.elim a b)))
    (zero : ∀ i,∀ x ∈ U i,∑ j,x j*v (i,j)=0)
    (bal : ∀ i,Balance a b (span ℝ (U i))) :
    Fintype.card I ≤ q*(d-1)+1 := by
  let w := Sum.elim a b
  let W (i) := span ℝ (U i)
  have size : finrank ℝ (span ℝ (Set.range w))=2*q := by
    rw [finrank_span_eq_card li,Fintype.card_sum,Fintype.card_fin,two_mul]
  have t := P50.general v alg w (Set.range w) U subset_span sub (by omega) zero
  have eq (i) : span ℝ (Set.range w) ⊓ W i = W i :=
    inf_eq_right.mpr (span_le.mpr ((sub i).trans (span_subset_span ℚ ℝ _)))
  have top : (∑ i,finrank ℝ (W i)) < d*(2*q) := by
    change (∑ i,finrank ℝ (span ℝ (Set.range w) ⊓ W i : Space d)) <
      d * finrank ℝ (span ℝ (Set.range w)) +
      finrank ℝ (span ℝ (Set.range w))*(Fintype.card (Fin q ⊕ Fin q)-finrank ℝ (span ℝ (Set.range w))) at t
    have h : (∑ i,finrank ℝ (span ℝ (Set.range w) ⊓ W i : Space d))=∑ i,finrank ℝ (W i) :=
      sum_congr rfl (fun i _ => congrArg (fun s : Space d => finrank ℝ s) (eq i))
    rw [h] at t
    simpa only [size,Fintype.card_sum,Fintype.card_fin,←two_mul,Nat.sub_self,mul_zero,add_zero] using t
  let A (j : Fin q) := univ.filter fun i => a j ∈ W i
  have cap (j) : (A j).card ≤ d-1 := by
    have nz : a j≠0 := li.ne_zero (Sum.inl j)
    apply le_trans _ (Q122Count.capacity hd (Q122Count.spark_of_independent v alg) (a j) 0 nz)
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h : W i ≤ LinearMap.ker (Pow50.row v i) := by
      apply span_le.mpr
      intro x hx
      change ∑ k, v (i,k)*x k=0
      simpa only [mul_comm (x _)] using zero i x hx
    have t : Tri119.proj v (a j) i=0 := h (mem_filter.mp hi).2
    exact t.trans (by simp [Tri119.proj])
  let S := univ.filter fun i => ∃ j,a j ∈ W i
  have sz : S.card ≤ q*(d-1) := by
    have e : S ⊆ univ.biUnion A := by
      intro i hi
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have l := (card_le_card e).trans ((card_biUnion_le).trans (sum_le_sum fun j _ => cap j))
    simpa using l
  have low (i) : q ≤ finrank ℝ (W i)+(if i ∈ S then q-2 else 0) := by
    by_cases e : i ∈ S
    · have t : 2 ≤ finrank ℝ (W i) := small li (bal i) (mem_filter.mp e).2
      rw [if_pos e];omega
    have t : q ≤ finrank ℝ (W i) := large li (bal i) (fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩))
    omega
  have l := sum_le_sum (s:=univ) fun i _ => low i
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_mem,univ_inter] at l
  by_contra! no
  have ub := Nat.mul_le_mul_right (q-2) sz
  have lb := Nat.mul_le_mul_right q (show q*(d-1)+2 ≤ Fintype.card I by omega)
  have h : (q*(d-1)+2)*q = d*(2*q)+q*(d-1)*(q-2) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q by omega)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left];ring
  omega
end Direct52

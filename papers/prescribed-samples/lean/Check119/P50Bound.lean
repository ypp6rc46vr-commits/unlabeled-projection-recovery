import Check119.P50Rows
namespace P50
open Module Submodule Set Algebra
variable {d t : ℕ} {I : Type} [Fintype I]

theorem budget (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (K : IntermediateField ℚ ℝ) (le : trdeg ℚ K ≤ t)
    (R : Submodule K (Vec d)) [FiniteDimensional K R] (ok : finrank K R ≤ finrank ℝ (realify R))
    (H : Submodule K (Vec d)) (hR : H ≤ R) (pos : 0 < finrank ℝ (realify H))
    (U : I → Submodule K (Vec d)) (uR : ∀ i,U i ≤ R)
    (z : ∀ i,∀ x ∈ U i,∑ j,x j*v (i,j)=0) :
    (∑ i,finrank ℝ (realify H ⊓ realify (U i) : Submodule ℝ (Vec d))) < d * finrank ℝ (realify H) + t := by
  classical
  letI := finiteDimensional_of_le hR
  let h := finrank K H
  let b := finBasis K H
  have ph : 0 < h := by rw [exact_dim ok hR] at pos;exact pos
  let l : Fin h := ⟨0,ph⟩
  obtain ⟨j,hc⟩ : ∃ j,(b l).val j ≠ 0 := by
    by_contra! no
    exact b.ne_zero l (Subtype.ext (funext no))
  let c := (b l).val j
  let J := {p : Fin h × Fin d // p ≠ (l,j)}
  let y := fun p : J => (b p.val.1).val p.val.2 / c
  let E := IntermediateField.adjoin K (range y)
  have base (k : Fin h) (a : Fin d) : (b k).val a / c ∈ E := by
    by_cases eq : (k,a) = (l,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      change c/c ∈ E
      rw [div_self hc]
      exact E.one_mem
    exact IntermediateField.subset_adjoin K _ ⟨⟨(k,a),eq⟩,rfl⟩
  have mem (x : Vec d) (hx : x ∈ H) (a : Fin d) : x a / c ∈ E := by
    let u : H := ⟨x,hx⟩
    have he := congrArg H.subtype (b.sum_repr u)
    rw [map_sum] at he
    change u.val a / c ∈ E
    rw [←show (∑ i,H.subtype (b.repr u i • b i)) = u.val from he,
      Finset.sum_apply,div_eq_mul_inv,Finset.sum_mul]
    apply E.sum_mem
    intro k _
    rw [map_smul,Pi.smul_apply,Algebra.smul_def,mul_assoc,←div_eq_mul_inv]
    exact E.mul_mem (E.algebraMap_mem _) (base k a)
  let A (i : I) := ((H ⊓ U i : Submodule K (Vec d)) : Set (Vec d))
  have w := total v hv A (fun i x hx => z i x hx.2) c hc (E.restrictScalars ℚ)
    (Q122.extend K le y) (fun _ x hx a => (IntermediateField.mem_restrictScalars ℚ).mpr (mem x hx.1 a))
  have card : Fintype.card J = h*d-1 := by
    unfold J
    rw [Fintype.card_subtype_compl (fun p => p = (l,j)),Fintype.card_subtype_eq,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have eq (i : I) : span ℝ (A i) = realify H ⊓ realify (U i) := meet ok hR (uR i)
  rw [card] at w
  refine lt_of_eq_of_lt (Finset.sum_congr rfl (fun i _ => congrArg (fun X : Submodule ℝ (Vec d) => finrank ℝ X) (eq i).symm)) ?_
  rw [exact_dim ok hR,mul_comm]
  have := Nat.mul_pos ph (Nat.zero_lt_of_lt j.isLt)
  unfold h at *
  exact lt_of_le_of_lt w (by omega)
end P50

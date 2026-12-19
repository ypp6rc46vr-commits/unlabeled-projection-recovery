import Check119.M122JacEnd
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low LinearMap
variable {K : Type} [Field K] [CharZero K] {I V : Type} [Fintype I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem count {x : I → K} (ix : AlgebraicIndependent ℚ x)
    (T : Derivation ℤ K K →ₗ[K] V)
    (kill : ∀ d : Derivation ℤ K K, T d = 0 → ∀ i, d (x i) = 0) :
    Fintype.card I ≤ finrank K V := by
  have surj : Function.Surjective (effects x) := by
    intro v
    obtain ⟨d,hd⟩ := prescribed ix v
    exact ⟨d,funext hd⟩
  obtain ⟨g,hg⟩ := (effects x).exists_rightInverse_of_surjective (range_eq_top.mpr surj)
  have inj : Function.Injective (T.comp g) := by
    intro u w uw
    have hv : T (g (u-w)) = 0 := (show (T.comp g) (u-w) = 0 by rw [map_sub,uw,sub_self])
    apply sub_eq_zero.mp
    have e : effects x (g (u-w)) = u-w := DFunLike.congr_fun hg (u-w)
    rw [← e];exact funext (kill _ hv)
  simpa [finrank_pi] using finrank_le_finrank_of_injective inj

variable {D : ℕ} {a b : Idx → K} {e : Grid ℕ} {h : Grid K[X]}
theorem turn_block (P : Input D e a b h) (hd : 2 ≤ D)
    {x : Fin (3*D+1) → K} (ix : AlgebraicIndependent ℚ x) (m : ℕ)
    (zeros : ∀ i, (delta (rows a h) (rows b (M122Jac.flip h))).eval (x i - m)⁻¹ = 0) : False := by
  let y := fun i => (x i - (m:K))⁻¹
  have iy : Function.Injective y := fun i j e =>
    ix.injective (sub_left_inj.mp (inv_injective e))
  have up := (M122Jac.rank P hd y iy zeros).2
  let T := (velocity P).codRestrict (ker (Jac e a b h)) (vel_ker P)
  have kill (d : Derivation ℤ K K) (z : T d = 0) (i) : d (x i) = 0 := by
    have hv : velocity P d = 0 := congrArg Subtype.val z
    have hz : d (y i) = 0 := d_root d _ P.bad (zeros i) (constant_delta P d hv)
    have r : x i = (y i)⁻¹ + m := by simp [y]
    rw [r,map_add,d.map_natCast,add_zero]
    by_cases he : y i = 0
    · rw [he,inv_zero,map_zero]
    have dt := d.leibniz (y i) (y i)⁻¹
    rw [mul_inv_cancel₀ he,d.map_one_eq_zero,hz,smul_zero,add_zero,smul_eq_mul] at dt
    exact (mul_eq_zero.mp dt.symm).resolve_left he
  have lo := count (V := ↥(ker (Jac e a b h))) ix T kill
  rw [Fintype.card_fin] at lo
  omega
end M122Pre
#print axioms M122Pre.count
#print axioms M122Pre.turn_block

import Check119.M122PreGrid
import Check119.M122PreCount
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
variable {K : Type} [Field K] {D : ℕ}

def dtrim (f : K[X]) (m : ℕ) (h : ∀ d : Derivation ℤ K K, dpoly d f ∈ degreeLT K m) :
    Derivation ℤ K K →ₗ[K] degreeLT K m where
  toFun d := ⟨dpoly d f,h d⟩
  map_add' _ _ := by apply Subtype.ext;ext i;simp
  map_smul' _ _ := by apply Subtype.ext;ext i;simp

theorem dfull (f : K[X]) (d : Derivation ℤ K K) :
    dpoly d f ∈ degreeLT K (f.natDegree+1) := by
  rw [mem_degreeLT,degree_lt_iff_coeff_zero]
  intro i hi
  rw [dcoeff,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),map_zero]

def pack (r s t w : K[X]) := (r*s)*(t*w)*((s*w-r*t)^2 - (t*w-r*s)^2)

theorem pack_scale (r s t w z y : K[X]) :
    pack (r*z) (s*y) (t*y) (w*z) = (z*y)^4 * pack r s t w := by
  unfold pack;ring

variable [CharZero K]
theorem bound_pack {r s t w : K[X]} (mr : r.Monic) (ms : s.Monic)
    {x : Fin (3*D+1) → K} (ix : AlgebraicIndependent ℚ x)
    (nz : pack r s t w ≠ 0) (zeros : ∀ i, (pack r s t w).eval (x i) = 0) :
    3*D+1 ≤ r.natDegree + s.natDegree + (t.natDegree+1) + (w.natDegree+1) := by
  let R := dtrim r _ (fun d => dlow d mr rfl)
  let S := dtrim s _ (fun d => dlow d ms rfl)
  let T := dtrim t _ (dfull t)
  let W := dtrim w _ (dfull w)
  let F := ((R.prod S).prod T).prod W
  have kill (d : Derivation ℤ K K) (z : F d = 0) (i) : d (x i) = 0 := by
    have zr : dpoly d r = 0 := congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.fst
      (congrArg Prod.fst z)))
    have zs : dpoly d s = 0 := congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.fst
      (congrArg Prod.fst z)))
    have zt : dpoly d t = 0 := congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.fst z))
    have zw : dpoly d w = 0 := congrArg Subtype.val (congrArg Prod.snd z)
    apply d_root d _ nz (zeros i)
    simp [pack,sq,Derivation.leibniz,zr,zs,zt,zw]
  have h := M122Pre.count ix F kill
  have fp (n : ℕ) : finrank K (degreeLT K n) = n := by
    rw [(degreeLTEquiv _ _).finrank_eq,finrank_pi,Fintype.card_fin]
  simpa only [finrank_prod,fp,Fintype.card_fin] using h
end M122Pre
#print axioms M122Pre.dtrim
#print axioms M122Pre.bound_pack

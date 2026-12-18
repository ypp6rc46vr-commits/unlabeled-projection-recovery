import Check119.M122JacVelocity
noncomputable section
namespace M122Jac
open Polynomial Module Finset TrivSqZeroExt M122Low LinearMap
variable {K : Type} [Field K] {e : Grid ℕ} {D : ℕ}
    {a b : Idx → K} {h : Grid K[X]} (P : Input D e a b h)
theorem d_rows (a : Idx → K) (p : Grid K[X]) (d : Derivation ℤ K K)
    (zero : ∀ i, d (a i) = 0) (flat : ∀ i j, dpoly d (p i j) = 0) (i : Idx) :
    dpoly d (rows a p i) = 0 := by
  have h := jet_map a p 0 d (by simp [zero]) i
  rw [jet_sq] at h
  have := congrArg snd h
  simpa [asJet,jet,flat] using this

include P
theorem constant_delta (d : Derivation ℤ K K) (z : velocity P d = 0) :
    dpoly d (delta (rows a h) (rows b (flip h))) = 0 := by
  obtain ⟨da',db'⟩ := logs P d
  rw [z] at da' db'
  have az (i) : d (a i) = 0 := by rw [da']; fin_cases i <;> simp [da]
  have bz (i) : d (b i) = 0 := by rw [db']; fin_cases i <;> simp [db]
  have flat (i j) : dpoly d (h i j) = 0 := congrArg
    (fun v : Param K e => (v.2 i j : K[X])) z
  have ar := d_rows _ _ d az flat
  have br := d_rows _ (flip h) d bz (fun i j => flat j i)
  simp [delta,pair,Derivation.leibniz,ar,br]

omit P in
def effects {I : Type} (x : I → K) : Derivation ℤ K K →ₗ[K] I → K where
  toFun d := fun i => d (x i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable [CharZero K]
theorem root_count {I : Type} [Fintype I] (x : I → K) (ix : AlgebraicIndependent ℚ x)
    (zeros : ∀ i, (delta (rows a h) (rows b (flip h))).eval (x i) = 0) :
    Fintype.card I ≤ finrank K (ker (Jac e a b h)) := by
  have surj : Function.Surjective (effects x) := by
    intro v
    obtain ⟨d,hd⟩ := prescribed ix v
    exact ⟨d,funext hd⟩
  obtain ⟨g,hg⟩ := (effects x).exists_rightInverse_of_surjective (range_eq_top.mpr surj)
  let F := ((velocity P).comp g).codRestrict (ker (Jac e a b h)) (fun v => vel_ker P (g v))
  have inj : Function.Injective F := by
    intro u w uw
    have hv : F (u-w) = 0 := by rw [map_sub,uw,sub_self]
    have zero : velocity P (g (u-w)) = 0 := congrArg
      (fun z : ker (Jac e a b h) => (z : Param K e)) hv
    apply sub_eq_zero.mp
    have e : effects x (g (u-w)) = u-w := DFunLike.congr_fun hg (u-w)
    rw [← e]
    funext i
    exact d_root (g (u-w)) _ P.bad (zeros i) (constant_delta P _ zero)
  simpa [finrank_pi] using finrank_le_finrank_of_injective inj

theorem impossible (hd : 2 ≤ D) (x : Fin (3*D+1) → K) (ix : AlgebraicIndependent ℚ x)
    (zeros : ∀ i, (delta (rows a h) (rows b (flip h))).eval (x i) = 0) : False := by
  have up := (rank P hd x ix.injective zeros).2
  have lo := root_count P x ix zeros
  rw [Fintype.card_fin] at lo
  omega
end M122Jac
#print axioms M122Jac.constant_delta
#print axioms M122Jac.root_count
#print axioms M122Jac.impossible

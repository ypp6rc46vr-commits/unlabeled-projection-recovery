import Check119.M122JacDeriv
noncomputable section
namespace M122Jac
open Polynomial Module Finset TrivSqZeroExt
variable {K : Type} [Field K] {e : Grid ℕ} {D : ℕ}
    {a b : Idx → K} {h : Grid K[X]}

def vscale (a b : Idx → K) (d : Derivation ℤ K K) : Fin 4 → K :=
  ![d (a 1)/a 1,d (a 2)/a 2,d (b 0)/b 0,d (b 1)/b 1]

def velocity (P : Input D e a b h) : Derivation ℤ K K →ₗ[K] Param K e where
  toFun d := (vscale a b d, fun i j => ⟨dpoly d (h i j),dlow d (P.mon i j) (P.deg i j)⟩)
  map_add' d f := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [vscale,add_div]
    · funext i j
      apply Subtype.ext
      ext l
      change (dpoly (d+f) _).coeff _ = (dpoly d _ + dpoly f _).coeff _
      simp
  map_smul' r d := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [vscale,mul_div_assoc]
    · funext i j
      apply Subtype.ext
      ext l
      change (dpoly (r • d) _).coeff _ = (r • dpoly d _).coeff _
      simp

theorem der_prod (a : Idx → K) (na : ∀ i, a i ≠ 0) (d : Derivation ℤ K K) :
    d (∏ i, a i) = (∏ i,a i) * ∑ i, d (a i)/a i := by
  let u := fun i => d (a i)/a i
  have h : asJet d (∏ i,a i) = jets a u := by
    rw [map_prod,jets]
    apply prod_congr rfl
    intro i _
    simp [u,mul_div_cancel₀,na,asJet]
  exact congrArg snd (h.trans (jets_eval a u))

variable (P : Input D e a b h)
include P

theorem logs (d : Derivation ℤ K K) :
    (∀ i, d (a i) = a i * da (velocity P d).1 i) ∧
    (∀ i, d (b i) = b i * db (velocity P d).1 i) := by
  have na (i) := prod_ne_zero_iff.mp P.nz i (mem_univ _)
  have nb (i) := prod_ne_zero_iff.mp (P.prod ▸ P.nz : ∏ j, b j ≠ 0) i (mem_univ _)
  have eq := congrArg d P.prod
  rw [der_prod _ na,der_prod _ nb,←P.prod] at eq
  have hsum := mul_left_cancel₀ P.nz eq
  obtain ⟨u,hu,hv⟩ := normal (fun i => d (a i)/a i) (fun i => d (b i)/b i)
    (by simp [P.first]) hsum
  have eq' : (velocity P d).1 = u := by
    funext j
    fin_cases j
    · exact (congrFun hu 1).symm
    · exact (congrFun hu 2).symm
    · exact (congrFun hv 0).symm
    · exact (congrFun hv 1).symm
  simp [eq',hu,hv,mul_div_cancel₀,na,nb]

omit P in
theorem jet_map (a : Idx → K) (h : Grid K[X]) (u : Idx → K) (d : Derivation ℤ K K)
    (du : ∀ i, d (a i) = a i * u i) (i : Idx) :
    asJet (dpoly d) (rows a h i) =
      (vary (a i) (u i) (h i) (fun j => dpoly d (h i j)))^2 := by
  have ec : asJet (dpoly d) (C (a i)) = jet (C (a i)) (C (a i * u i)) := by
    apply TrivSqZeroExt.ext <;> simp [asJet,jet,du]
  rw [rows,entry,map_pow,map_mul,map_prod,ec]
  rfl

theorem vel_ker (d : Derivation ℤ K K) : Jac e a b h (velocity P d) = 0 := by
  have q := congrArg (asJet (dpoly d)) (sub_eq_zero.mpr P.eq)
  rw [map_sub,map_sum,map_sum,map_zero] at q
  simp_rw [jet_map a h _ d (logs P d).1,jet_map b (flip h) _ d (logs P d).2] at q
  change Gjet a b h (velocity P d) = 0 at q
  rw [(normalized P).1] at q
  exact congrArg snd q
end M122Jac
#print axioms M122Jac.velocity
#print axioms M122Jac.logs
#print axioms M122Jac.vel_ker

import Check119.M122PreObs
import Check119.M122PreNonzero
import Check119.M122PreZero
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
variable {K : Type} [Field K] [CharZero K] {D : ℕ}

theorem upper (hd : 2 ≤ D) {x : Fin (3*D+1) → K} (ix : AlgebraicIndependent ℚ x)
    {p q : Fin 4 → K[X]} (hp : ∀ i,(p i).natDegree ≤ D) (hq : ∀ i,(q i).natDegree ≤ D)
    (obs : ∀ i, ∃ g : Equiv.Perm (Fin 4), ∀ j,(p j).eval (x i) = (q (g j)).eval (x i)) :
    ∃ g : Equiv.Perm (Fin 4), ∀ j,p j=q (g j) := by
  choose g hg using obs
  have eq (i) := observe (x i) (g i) (hg i)
  have hs := interp ix.injective (S_deg hp) (S_deg hq) (fun i => (eq i).2.1)
  have hu := interp ix.injective (U_deg hp) (U_deg hq) (fun i => (eq i).2.2.1)
  have sm (a : Four → K[X]) (ha : ∀ i,(a i).natDegree ≤ D) : (∑ j,a j).natDegree ≤ 3*D :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => (ha i).trans (by omega))
  have h := interp ix.injective (sm p hp) (sm q hq) (fun i => (eq i).1)
  apply match_all h hs hu
  by_cases nz : U (tetra p) = 0
  · exact zero hd ix (tetra_deg hp) (tetra_deg hq) nz (hu.symm.trans nz) hs
      (fun i => (eq i).2.2.2)
  · exact nonzero hd ix (tetra_deg hp) (tetra_deg hq) hu nz hs (fun i => (eq i).2.2.2)
end M122Pre
#print axioms M122Pre.upper

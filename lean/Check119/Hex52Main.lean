import Check119.Hex52Six
import Check119.Hex52Setup
import Check119.HexFlat52Inside
import Check119.Three52
set_option maxHeartbeats 1300000
namespace Hex52
open P50 Flag50 Finset MeasureTheory
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}

theorem Case.impossible (c : Case v X Y σ) : False := by
  obtain ⟨r,pos,ex⟩ := c.reduce
  let S := univ.filter fun i => rank X Y (σ i)=2
  have k (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have big : 2*(d-1)<S.card := c.plentiful r (fun i => pos (σ i)) ex
  obtain ⟨J,u,f,dj,sp,jf,axes⟩ := c.frame r S big k
  have no (p) : rank X Y p ≠ 1 := by have := pos p;omega
  obtain ⟨i,few⟩ := HexFlat52.small c.cx r no J u f sp jf axes dj
  exact big.not_ge (c.short J (f 0) (jf 0) i few S (fun l hl =>
    HexFlat52.inside c.cx r no J u f sp jf axes (σ l) (k l hl)))

theorem uniform (hd : 10 ≤ d) (v : Fin (3*d-1) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) : Recover 6 v := by
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := setup v alg hd bad
  exact c.impossible

theorem threshold (hd : 10 ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ, Recover 6 v} (3*d-1) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover 6 v} (3*d-1) := by
  have ae : ∀ᵐ v : Fin (3*d-1) × Fin d → ℝ ∂volume,Recover 6 v :=
    (Q122.ae_independent _).mono (uniform hd)
  refine ⟨⟨ae.exists,?_⟩,⟨ae,?_⟩⟩
  · rintro m ⟨v,hv⟩
    exact le_of_not_gt (fun h => Three52.six (by omega) h v hv)
  intro m hm
  change ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover 6 v at hm
  obtain ⟨v,hv⟩ := hm.exists
  exact le_of_not_gt (fun h => Three52.six (by omega) h v hv)
end Hex52

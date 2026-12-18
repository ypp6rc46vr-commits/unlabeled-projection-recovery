import Check119.Hept52Seven
import Check119.Hept52Setup
import Check119.HeptFlat52Inside
set_option maxHeartbeats 1400000
namespace Hept52
open P50 Flag50 Finset MeasureTheory
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}

theorem Case.impossible (c : Case v X Y σ) : False := by
  obtain ⟨r,pos,big⟩ := c.reduce
  let S := univ.filter fun i => rank X Y (σ i)=2
  have k (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  rcases r with r|r
  · obtain ⟨J,u,f,dj,sp,jf,axes⟩ := c.frame r S big k
    have no (p) : rank X Y p ≠ 1 := by have := pos p;omega
    obtain ⟨i,few⟩ := HeptFlat52.small c.cx r no J u f sp jf axes dj
    exact big.not_ge (c.short J (f 0) (jf 0) i few S (fun l hl =>
      HeptFlat52.inside c.cx r no J u f sp jf axes (σ l) (k l hl)))
  exact big.not_ge (c.eight r S k)

theorem uniform (hd : 17 ≤ d) (v : Fin (3*d+3) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) : Recover 7 v := by
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := setup v alg hd bad
  exact c.impossible

def someRows (d : ℕ) := {m : ℕ | ∃ v : Fin m × Fin d → ℝ, Recover 7 v}
def typicalRows (d : ℕ) := {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover 7 v}
noncomputable def minimum (d : ℕ) := sInf (someRows d)
noncomputable def typical (d : ℕ) := sInf (typicalRows d)

theorem threshold (hd : 17 ≤ d) :
    IsLeast (someRows d) (minimum d) ∧ IsLeast (typicalRows d) (typical d) ∧
    3*d-1 ≤ minimum d ∧ minimum d ≤ typical d ∧ typical d ≤ 3*d+3 := by
  have ae : ∀ᵐ v : Fin (3*d+3) × Fin d → ℝ ∂volume,Recover 7 v :=
    (Q122.ae_independent _).mono (uniform hd)
  have a : IsLeast (someRows d) (minimum d) :=
    ⟨Nat.sInf_mem ⟨_,ae.exists⟩,fun _ t => Nat.sInf_le t⟩
  have b : IsLeast (typicalRows d) (typical d) :=
    ⟨Nat.sInf_mem ⟨_,ae⟩,fun _ t => Nat.sInf_le t⟩
  obtain ⟨w,hw⟩ := a.1
  have u : ∀ᵐ v : Fin (typical d) × Fin d → ℝ ∂volume,Recover 7 v := b.1
  exact ⟨a,b,le_of_not_gt (fun h => Three52.seven (by omega) h w hw),a.2 u.exists,b.2 ae⟩
end Hept52

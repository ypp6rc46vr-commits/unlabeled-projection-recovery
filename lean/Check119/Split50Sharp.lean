import Check119.Split50Induct
import Check119.Pow50
namespace Flag50
open MeasureTheory
noncomputable section
variable {d n : ℕ}

theorem typical (d n m : ℕ)
    (h : ∀ v : Fin m × Fin d → ℝ, AlgebraicIndependent ℚ v → Recover n v) :
    (∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover n v) ∧
      ∃ v : Fin m × Fin d → ℝ, Recover n v := by
  have a := (Q122.ae_independent _).mono h
  exact ⟨a,a.exists⟩

theorem nonpower (hd : 2 ≤ d) (hn : 2 ≤ n) (np : ∀ k : ℕ,n≠2^k) :
    let m := ⌊cutoff d n⌋₊+1
    (∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover n v) ∧
      ∃ v : Fin m × Fin d → ℝ, Recover n v := by
  intro m
  apply typical
  intro v alg
  by_contra bad
  have t : cutoff d n < (Fintype.card (Fin m) : ℝ) := by
    rw [Fintype.card_fin];unfold m;rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  obtain ⟨k,e,_⟩ := necessary hd hn alg t bad
  exact np k e

theorem all_high (hd : 2 ≤ d) (hn : 2 ≤ n) (big : (B n+1)*(C n+1)*L n ≤ d) :
    let m := ⌊((d:ℝ)-1)*L n⌋₊+1
    (∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover n v) ∧
      ∃ v : Fin m × Fin d → ℝ, Recover n v := by
  intro m
  apply typical
  intro v alg
  apply high hd hn alg big
  rw [Fintype.card_fin];unfold m;rw [Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem sharp (hd : 2 ≤ d) (hn : 2 ≤ n) (k : ℕ) (e : n=2^k)
    (big : (B n+1)*(C n+1)*L n ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ, Recover n v} ((k+1)*(d-1)+1) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover n v} ((k+1)*(d-1)+1) := by
  have l : L n = k+1 := by
    rw [e,L,N,Nat.cast_pow,Nat.cast_ofNat,Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow,Ent50.log_two]
    ring
  let M := (k+1)*(d-1)+1
  obtain ⟨ae,ex⟩ := typical d n M (by
    intro v alg
    apply high hd hn alg big
    rw [Fintype.card_fin,l]
    unfold M
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    linarith)
  have low (m) (v : Fin m × Fin d → ℝ) (ok : Recover n v) : M ≤ m := by
    by_contra! small
    rw [e] at ok
    exact Pow50.lower d k m hd (Nat.le_of_lt_succ small) v ok
  refine ⟨⟨ex,?_⟩,⟨ae,?_⟩⟩
  · rintro m ⟨v,ok⟩;exact low m v ok
  intro m h
  change ∀ᵐ v : Fin m × Fin d → ℝ ∂volume,Recover n v at h
  obtain ⟨v,ok⟩ := h.exists
  exact low m v ok
end
end Flag50

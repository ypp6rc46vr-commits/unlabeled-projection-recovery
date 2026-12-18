import Check119.Hept52Main
namespace Hept52
open Filter Topology

theorem squeeze (m : ℕ → ℕ) (bound : ∀ d,17 ≤ d → 3*d-1 ≤ m d ∧ m d ≤ 3*d+3) :
    Tendsto (fun d => (m d : ℝ) / d) atTop (𝓝 3) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (3/ε)
  refine ⟨max 17 n,?_⟩
  intro d hd
  obtain ⟨a,b⟩ := max_le_iff.mp hd
  have h : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have e : (3:ℝ) < ε*d := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hn.trans_le (by exact_mod_cast b))
  obtain ⟨l,u⟩ := bound d a
  have lo : 3*(d:ℝ) ≤ (m d:ℝ)+1 := by exact_mod_cast (show 3*d ≤ m d+1 by omega)
  have hi : (m d:ℝ) ≤ 3*d+3 := by exact_mod_cast u
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ h]
    linarith
  rw [sub_lt_iff_lt_add,div_lt_iff₀ h]
  linarith

theorem limits : Tendsto (fun d => (minimum d : ℝ) / d) atTop (𝓝 3) ∧
    Tendsto (fun d => (typical d : ℝ) / d) atTop (𝓝 3) := by
  constructor
  · apply squeeze
    intro d hd
    obtain ⟨_,_,l,w,u⟩ := threshold hd
    exact ⟨l,w.trans u⟩
  apply squeeze
  intro d hd
  obtain ⟨_,_,l,w,u⟩ := threshold hd
  exact ⟨l.trans w,u⟩
end Hept52

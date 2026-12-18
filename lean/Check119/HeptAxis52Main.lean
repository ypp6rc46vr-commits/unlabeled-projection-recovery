import Check119.HeptAxis52Bound
set_option maxHeartbeats 1000000
namespace Hept52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem axisFive (c : Case v X Y σ) (r : dim X Y=5) (a : P50.rank X Y g=1) : False := by
  have hd := c.hd
  have lo (i) (n : ¬ line X Y g ≤ line X Y (σ i)) : 2 ≤ P50.rank X Y (σ i) := by
    have := (c.axisAway a n).2
    omega
  have mild := c.axisLower g 2 lo
  have high (i) (n : ¬ line X Y g ≤ line X Y (σ i)) : 3 ≤ P50.rank X Y (σ i) := by
    have := lo i n
    by_contra! e
    have b : P50.rank X Y (σ i)=2 := by omega
    have := c.axisPairFive r a b n
    omega
  have := c.axisLower g 3 high
  have t := c.cap g
  rw [r,a] at t
  norm_num [price] at t
  omega

theorem axisSix (c : Case v X Y σ) (r : dim X Y=6) (a : P50.rank X Y g=1) : False := by
  have lo := c.axisLower g 3 (fun _ n => by have := (c.axisAway a n).2;omega)
  have t := c.cap g
  rw [r,a] at t
  norm_num [price] at t
  have := c.hd
  omega

theorem axisSeven (c : Case v X Y σ) (r : dim X Y=7) (a : P50.rank X Y g=1) : False := by
  have lo := c.axisLower g 4 (fun _ n => by have := (c.axisAway a n).2;omega)
  have t := c.cap g
  rw [r,a] at t
  norm_num [price] at t
  have := c.hd
  omega

end
end Hept52.Case
#print axioms Hept52.Case.axisFive
#print axioms Hept52.Case.axisSix
#print axioms Hept52.Case.axisSeven

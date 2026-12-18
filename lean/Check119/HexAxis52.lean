import Check119.HexAxis52Cost
import Check119.HexAxis52Fibre
import Check119.Hex52Split
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HexAxis52
open Hex52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}
variable {g h : Perm 5}

theorem free_cap (c : Case v X Y σ) (r : dim X Y=5) (a : rank X Y g=1) :
    (free X Y g σ).card ≤ d-1 := by
  by_contra! big
  apply c.unsplit g
  apply repeated c g _ big
  intro i hi
  obtain ⟨b,n⟩ := (mem_free _).mp hi
  exact three_pairs c r a b n

theorem five (c : Case v X Y σ) (r : dim X Y=5) (a : rank X Y g=1)
    (only : ∀ i,rank X Y (σ i)=1 → line X Y (σ i)=line X Y g) : False := by
  obtain ⟨_,q⟩ := lower c g only
  have cap := c.cap g
  rw [r,a,show price 5 5 5 1=9 by decide] at cap
  have := c.hd
  have := free_cap c r a
  omega

end
end HexAxis52
#print axioms HexAxis52.free_cap
#print axioms HexAxis52.five

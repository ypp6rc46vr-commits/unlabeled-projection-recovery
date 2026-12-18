import Check119.TriHalf
import Check119.TriBalance
namespace Tri119
open Finset TriGeneric119
variable {I : Type} [Fintype I] {d : ℕ}

theorem color (n : Fintype.card I = 2*d) (c : I → Color) :
    Typical {v : Table I d | Solid c v} := by
  classical
  by_cases h : Heavy c d
  · exact spark.mono (fun _ s => heavy s c h n)
  by_cases t : ∀ b a, 2*freq (side c b) (fun i => (c i).2) a < (side c b).card
  · obtain ⟨w,hw⟩ := balanced c n t
    let L : I → Bool → V →ₗ[ℝ] ℝ := fun i b => (LinearMap.proj b).comp (diff (c i))
    refine (transfer (d:=d) L ⟨w,fun x hx => hw x (fun i => (plane_iff _ _).mpr (funext (hx i)))⟩).mono ?_
    intro v hv x hx
    have e := hv x (fun i b => congrFun ((plane_iff _ _).mp (hx i)) b)
    exact ⟨(false,0),fun k => by rw [e,plane_iff,map_zero]⟩
  push Not at t
  obtain ⟨b,a,z⟩ := t
  rw [side_freq] at z
  exact half c n h (b,a) z

theorem simultaneous (n : Fintype.card I = 2*d) :
    Typical {v : Table I d | Spark v ∧ ∀ c : I → Color, Solid c v} :=
  spark.inter (all_typical (color n))

end Tri119
#print axioms Tri119.simultaneous

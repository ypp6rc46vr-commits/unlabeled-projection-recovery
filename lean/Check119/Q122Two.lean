import Check119.Q122TwoRows
namespace Two122
open Cube122 Module Equiv Tri119
noncomputable section

theorem exclude {I : Type} [Fintype I] {d : ℕ} {V : I × Fin d → ℝ}
    {X Y : S → Space d} {σ : I → Perm S}
    (hd : 3 ≤ d) (m : Fintype.card I = 3*d-2) (alg : AlgebraicIndependent ℚ V)
    (h : ∀ i a,proj V (X a) i=proj V (Y (σ i a)) i)
    (off : ∀ i j,X i≠Y j) (rk : finrank ℝ (LinearMap.range (pairMap X Y)) ≤ 2) :
    False := by
  have q := bound V alg (fun j => X 0-Y j) (fun j => sub_ne_zero.mpr (off 0 j))
    (rank_le rk) (fun i => σ i 0) (by
      intro i
      change (X 0-Y (σ i 0)) ⬝ᵥ (fun k => V (i,k))=0
      rw [dotProduct_comm,dotProduct_sub]
      exact sub_eq_zero.mpr (h i 0))
  omega
end
end Two122
#print axioms Two122.pencil
#print axioms Two122.rank_le
#print axioms Two122.bound
#print axioms Two122.exclude

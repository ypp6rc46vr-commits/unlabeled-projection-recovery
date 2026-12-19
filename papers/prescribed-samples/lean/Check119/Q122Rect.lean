import Check119.Q122RectFact
namespace Rect122
noncomputable section
open Cube122 Module Equiv Tri119
variable {d : ℕ} {X Y : S → Space d} {s t : Perm S}
variable {I : Type} [Fintype I] {V : I × Fin d → ℝ} {σ : I → Perm S}

theorem exclude (hd : 3 ≤ d) (alg : AlgebraicIndependent ℚ V)
    (h : ∀ i a,proj V (X a) i=proj V (Y (σ i a)) i)
    (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) (ht : finrank ℝ (line X Y t)=1)
    (st : line X Y s≠line X Y t)
    (cost : 4*d-2 ≤ ∑ i,finrank ℝ (line X Y (σ i)))
    (sq : d=3 → ∀ w : Space d,(∑ a,(pairing d w (X a))^2) = ∑ a,(pairing d w (Y a))^2) :
    False := by
  obtain ⟨p⟩ := form rk cx off hs ht st
  by_cases e : d=3
  · let c := fun _ : Fin 1 => p.u
    let K := IntermediateField.adjoin ℚ (Set.range c)
    have le : Algebra.trdeg ℚ K ≤ ((1:ℕ):Cardinal) := by simpa using Q122.trdeg_adjoin ℚ c
    have hu : p.u ∈ K := IntermediateField.subset_adjoin _ _ ⟨0,rfl⟩
    have hv : p.v ∈ K := by
      have q := p.product rk (sq e)
      have n : p.u ≠ 0 := by intro u;rw [u,zero_mul] at q;norm_num at q
      rw [show p.v=p.u⁻¹*(-1) by rw [←q,inv_mul_cancel_left₀ n]]
      exact K.mul_mem (K.inv_mem hu) (K.neg_mem K.one_mem)
    have q := p.bound alg h rk K le hu hv
    omega
  let c : Fin 2 → ℝ := ![p.u,p.v]
  let K := IntermediateField.adjoin ℚ (Set.range c)
  have le : Algebra.trdeg ℚ K ≤ ((2:ℕ):Cardinal) := by simpa using Q122.trdeg_adjoin ℚ c
  have hu : p.u ∈ K := IntermediateField.subset_adjoin _ _ ⟨0,rfl⟩
  have hv : p.v ∈ K := IntermediateField.subset_adjoin _ _ ⟨1,rfl⟩
  have q := p.bound alg h rk K le hu hv
  omega
end
end Rect122
#print axioms Rect122.form
#print axioms Rect122.rank_le
#print axioms Rect122.Form.product
#print axioms Rect122.Form.bound
#print axioms Rect122.exclude

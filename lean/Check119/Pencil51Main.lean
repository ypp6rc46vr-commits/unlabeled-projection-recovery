import Check119.Pencil51Collapse
set_option maxHeartbeats 950000
namespace Pencil51
noncomputable section
open P50 F51Plane Two122 Finset
variable {I : Type} [Fintype I] {V : I × Fin 3 → ℝ} {Z : H → Vec 3} {U : Submodule ℝ (Vec 3)}


open Submodule

theorem coords {u v : Vec 3} {X : Side 4 3}
    (mem : ∀ a,X a ∈ span ℝ ({u,v} : Set (Vec 3))) :
    ∃ P : Side 4 2,∀ a,lin u v (P a)=X a := by
  choose p q h using fun a => mem_span_pair.mp (mem a)
  exact ⟨fun a => ![p a,q a],h⟩

theorem rayInCoords {u v : Vec 3} (inj : Function.Injective (lin u v)) {p q w : Vec 2}
    (r : Ray (lin u v p - lin u v q) (lin u v w)) : Ray (p-q) w := by
  obtain ⟨c,n,e⟩ := r
  refine ⟨c,n,inj ?_⟩
  simpa only [lin,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,sub_add_sub_comm,
    smul_add,smul_smul] using e

theorem exclude_two (V : I × Fin 3 → ℝ) (alg : AlgebraicIndependent ℚ V) (m : 7 ≤ Fintype.card I)
    (X Y : Side 4 3) (off : ∀ a b,X a ≠ Y b) (σ : I → P50.Perm 4)
    (z : ∀ i a,∑ j,diff X Y (σ i) a j*V (i,j)=0) : 3 ≤ P50.dim X Y := by
  by_contra! low
  have rk : P50.dim X Y ≤ 2 := by omega
  obtain ⟨W,τ,g,nz,mem,sepW,zero,free,ev,ray⟩ := selectRows alg m X Y off σ z rk
  obtain ⟨u,v,w,nu,pl,inj,r⟩ := normalize rk nz mem sepW
  have independent := slopeIndependent alg m nz g zero nu r
  obtain ⟨P,hP⟩ := coords (u:=u) (v:=v) (X:=X)
    (fun a => by rw [← pl];exact subset_span (Or.inl (Set.mem_range_self _)))
  obtain ⟨Q,hQ⟩ := coords (u:=u) (v:=v) (X:=Y)
    (fun a => by rw [← pl];exact subset_span (Or.inr (Set.mem_range_self _)))
  have forced (j a) : Ray (P a - Q (τ j a)) (coef w j) := by
    apply rayInCoords inj
    rw [hP,hQ]
    exact rayTrans (ray j a) (r j)
  exact off 0 0 (by rw [← hP,← hQ,collapsePlane independent free ev P Q forced])

end
end Pencil51
#print axioms Pencil51.coords
#print axioms Pencil51.rayInCoords
#print axioms Pencil51.exclude_two

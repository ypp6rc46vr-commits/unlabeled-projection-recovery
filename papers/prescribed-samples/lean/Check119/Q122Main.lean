import Check119.Q122Plane
import Check119.Q122Exclude
import Check119.Q122ParamAE
namespace Q122
open Cube122 Module Finset Algebra Tri119 MeasureTheory
variable {d : ℕ}
def Recovers (v : Fin (3*d-2) × Fin d → ℝ) : Prop :=
  ∀ X Y : S → Space d,
    (∀ i, ∃ σ : Equiv.Perm S, ∀ a, proj v (X a) i = proj v (Y (σ a)) i) →
    ∃ σ : Equiv.Perm S, ∀ a,X a=Y (σ a)

theorem four (hd : 2 ≤ d) (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    Recovers v := by
  rcases hd.eq_or_lt with eq|lt
  · subst d;exact Q122Latin.plane v alg
  intro X Y h
  choose σ eq using h
  by_contra bad
  have m := Fintype.card_fin (3*d-2)
  obtain ⟨off,_,_,cent,edge⟩ := Q122Count.necessary v X Y σ lt.le m
    (Q122Count.spark_of_independent v alg) eq bad
  let c : Space d := (4:ℝ)⁻¹ • ∑ a,X a
  have cx : ∑ a,(X a-c) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,sub_eq_zero]
    unfold c
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
  have cy : ∑ a,(Y a-c) = 0 := by
    rw [sum_sub_distrib,←cent,←sum_sub_distrib];exact cx
  apply exclude (X:=fun a => X a-c) (Y:=fun a => Y a-c) (σ:=σ) lt m alg _ _ cx cy
    (fun a b => (edge a b).2)
  · intro i a
    have w := eq i a
    simp only [proj,Pi.sub_apply,smul_sub,sum_sub_distrib] at w ⊢
    rw [w]
  · exact fun i j e => off i j (sub_left_inj.mp e)

theorem four_ae (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ v : Fin (3*d-2) × Fin d → ℝ ∂volume, Recovers v :=
  (ae_independent _).mono (four hd)

theorem four_exists (d : ℕ) (hd : 2 ≤ d) :
    ∃ v : Fin (3*d-2) × Fin d → ℝ, Recovers v :=
  (four_ae d hd).exists
end Q122
#print axioms Q122.four
#print axioms Q122.four_ae
#print axioms Q122.four_exists

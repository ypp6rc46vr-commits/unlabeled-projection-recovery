import Check119.Hex52High
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HexFlat52
open Hex52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}


theorem small_fiber {A : Type} (t : Fin 6 → A) (h : 3 ≤ (univ.image t).card) :
    ∃ j,(univ.filter fun i => t i=t j).card ≤ 2 := by
  by_contra! no
  have b : (∑ _ ∈ univ.image t, 3) ≤
      (∑ a ∈ univ.image t,(univ.filter fun i => t i=a).card) := by
    apply sum_le_sum
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact no j
  have e : Set.MapsTo t (univ : Finset (Fin 6)) (univ.image t) :=
    fun i hi => mem_image_of_mem _ hi
  rw [←card_eq_sum_card_fiberwise e,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at b
  omega

theorem options (J : Submodule ℝ (Pair 5)) (k : 3 ≤ finrank ℝ J)
    (s : Perm 5) (js : J ≤ L s) :
    ∃ a,∃ U : Finset (Fin 6), U.card ≤ 2 ∧ ∀ g : Perm 5,J ≤ L g → g a ∈ U := by
  let t : Fin 6 → Dual ℝ J := fun i =>
    { toFun := fun x => x.val.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let D := univ.image t
  let F := LinearMap.pi (fun i : ↥D => i.val)
  have inj : Function.Injective F := by
    intro x y he
    have e (i) : x.val.1 i = y.val.1 i := congrFun he ⟨t i,mem_image_of_mem t (mem_univ i)⟩
    apply Subtype.ext
    apply Prod.ext (funext e)
    funext j
    obtain ⟨i,rfl⟩ := s.surjective j
    rw [←(graph _ _).mp (js x.property),←(graph _ _).mp (js y.property),e]
  have b := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at b
  obtain ⟨a,ha⟩ := small_fiber t (k.trans b)
  refine ⟨a,(univ.filter fun i => t i=t a).image s,card_image_le.trans ha,fun g jg => ?_⟩
  refine mem_image.mpr ⟨s.symm (g a),mem_filter.mpr ⟨mem_univ _,?_⟩,s.apply_symm_apply _⟩
  apply LinearMap.ext
  intro x
  change x.val.1 _ = x.val.1 _
  rw [(graph _ _).mp (js x.property),Equiv.apply_symm_apply,(graph _ _).mp (jg x.property) a]

theorem cap (σ : I → Perm 5) (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (a : Fin 6) (U : Finset (Fin 6)) (n : U.card ≤ 2)
    (inside : ∀ i ∈ S,σ i a ∈ U) : S.card ≤ 2*(d-1) := by
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo (fun i => σ i a) S U from fun i h => inside i h)]
  calc
    _ ≤ ∑ _b ∈ U,(d-1) := sum_le_sum fun b _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (edge a b)
    _ ≤ 2*(d-1) := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ n

theorem shared (σ : I → Perm 5) (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (J : Submodule ℝ (Pair 5)) (k : 3 ≤ finrank ℝ J) (S : Finset I)
    (h : ∀ i ∈ S,J ≤ L (σ i)) : S.card ≤ 2*(d-1) := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨a,U,n,p⟩ := options J k (σ i) (h i hi)
  exact cap σ edge S a U n (fun j hj => p _ (h j hj))

end
end HexFlat52
#print axioms HexFlat52.small_fiber
#print axioms HexFlat52.options
#print axioms HexFlat52.cap
#print axioms HexFlat52.shared

import Check119.P50Formal
import Check119.P50Shared
import Check119.Hex52Base
import Check119.Q122Prices
namespace Hex52
open P50
open Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d n : ℕ}

theorem single_fiber {A : Type} (t : Fin 6 → A) (h : 4 ≤ (univ.image t).card) :
    ∃ j, ∀ i,t i=t j → i=j := by
  by_contra! no
  have b : (∑ _ ∈ univ.image t, 2) ≤
      (∑ a ∈ univ.image t,(univ.filter fun i => t i=a).card) := by
    apply sum_le_sum
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨i,eq,ne⟩ := no j
    exact one_lt_card_iff_nontrivial.mpr ⟨i,by simp [eq],j,by simp,ne⟩
  have e : Set.MapsTo t (univ : Finset (Fin 6)) (univ.image t) :=
    fun i hi => mem_image_of_mem _ hi
  rw [←card_eq_sum_card_fiberwise e,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at b
  omega

theorem singleton (J : Submodule ℝ (Pair 5)) (k : 4 ≤ finrank ℝ J)
    (s : Perm 5) (js : J ≤ L s) :
    ∃ a,∀ g : Perm 5,J ≤ L g → g a = s a := by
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
  obtain ⟨a,ha⟩ := single_fiber t (k.trans b)
  refine ⟨a,fun g jg => ?_⟩
  have eq : t (s.symm (g a)) = t a := by
    apply LinearMap.ext
    intro x
    change x.val.1 _ = x.val.1 _
    rw [(graph _ _).mp (js x.property),Equiv.apply_symm_apply,(graph _ _).mp (jg x.property) a]
  exact (s.symm_apply_eq.mp (ha _ eq))

theorem shared (σ : I → Perm 5) (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (J : Submodule ℝ (Pair 5)) (k : 4 ≤ finrank ℝ J) (A : Finset I)
    (h : ∀ i ∈ A,J ≤ L (σ i)) : A.card ≤ d-1 := by
  rcases A.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨a,p⟩ := singleton J k (σ i) (h i hi)
  exact (card_le_card (show A ⊆ univ.filter fun j => σ j a=σ i a from
    fun j hj => mem_filter.mpr ⟨mem_univ _,p _ (h j hj)⟩)).trans (edge _ _)

theorem few (X Y : Side 5 d) (cx : ∑ i,X i=0) (σ : I → Perm 5)
    (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (rk : dim X Y = 7) :
    (univ.filter fun i => rank X Y (σ i)=2).card ≤ d-1 := by
  have eq : finrank ℝ (K X Y) = 4 := by have := dimK X Y cx;omega
  apply shared σ edge (K X Y) eq.ge
  intro i hi
  have j := (mem_filter.mp hi).2
  have f := intersect X Y (σ i)
  have g : K X Y ⊓ L (σ i) = K X Y := eq_of_le_of_finrank_eq inf_le_left (by omega)
  exact inf_eq_left.mp g

theorem high (V : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ V)
    (hd : 10 ≤ d) (m : Fintype.card I = 3*d-1) (X Y : Side 5 d)
    (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (off : ∀ a b,X a ≠ Y b) (σ : I → Perm 5)
    (z : ∀ i a,∑ j,diff X Y (σ i) a j*V (i,j)=0)
    (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1) :
    dim X Y ≤ 6 := by
  by_contra! large
  let p i := rank X Y (σ i)
  have ub (i) : dim X Y ≤ p i + 5 ∧ p i ≤ 5 := bounds X Y _ cx cy
  have cap (i) : ∑ j,p j < d * dim X Y + price 5 5 (dim X Y) (p i) := seven V alg X Y cx cy off σ z _
  have pos (i) : 2 ≤ p i := by have := ub i;omega
  by_cases two : ∃ i,p i=2
  · obtain ⟨i,hi⟩ := two
    have r : dim X Y = 7 := by have := ub i;omega
    have u := cap i
    rw [r,hi] at u
    norm_num [price] at u
    have l := Q122.cost_lb p 2 pos
    have t : (univ.filter fun i => p i=2).card ≤ d-1 := few X Y cx σ edge r
    omega
  push Not at two
  have three (i) : 3 ≤ p i := by have := pos i;have := two i;omega
  by_cases tr : ∃ i,p i=3
  · obtain ⟨i,hi⟩ := tr
    have r : dim X Y = 7 ∨ dim X Y = 8 := by have := ub i;omega
    have u := cap i
    have l := Q122.total_lb p 3 three
    rcases r with h|h <;> rw [h,hi] at u <;> norm_num [price] at u <;> omega
  push Not at tr
  have four (i) : 4 ≤ p i := by have := three i;have := tr i;omega
  by_cases fo : ∃ i,p i=4
  · obtain ⟨i,hi⟩ := fo
    have r : dim X Y = 7 ∨ dim X Y = 8 ∨ dim X Y = 9 := by have := ub i;omega
    have u := cap i
    have l := Q122.total_lb p 4 four
    rcases r with h|h|h <;> rw [h,hi] at u <;> norm_num [price] at u <;> omega
  push Not at fo
  have five (i) : 5 ≤ p i := by have := four i;have := fo i;omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have l := Q122.total_lb p 5 five
  have u := cap i
  have hi := (ub i).2.antisymm (five i)
  have r : dim X Y = 7 ∨ dim X Y = 8 ∨ dim X Y = 9 ∨ dim X Y=10 := by have := ub i;omega
  rcases r with h|h|h|h <;> rw [h,hi] at u <;> norm_num [price] at u <;> omega
end Hex52

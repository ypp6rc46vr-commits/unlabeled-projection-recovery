import Check119.P50Formal
namespace P50
open Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d n : ℕ}

theorem single_fiber {A : Type} (t : Fin 5 → A) (h : 3 ≤ (univ.image t).card) :
    ∃ j, ∀ i,t i=t j → i=j := by
  by_contra! no
  have b : (∑ _ ∈ univ.image t, 2) ≤
      (∑ a ∈ univ.image t,(univ.filter fun i => t i=a).card) := by
    apply sum_le_sum
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨i,eq,ne⟩ := no j
    exact one_lt_card_iff_nontrivial.mpr ⟨i,by simp [eq],j,by simp,ne⟩
  have e : Set.MapsTo t (univ : Finset (Fin 5)) (univ.image t) :=
    fun i hi => mem_image_of_mem _ hi
  rw [←card_eq_sum_card_fiberwise e,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at b
  omega

theorem singleton (J : Submodule ℝ (Pair 4)) (k : 3 ≤ finrank ℝ J)
    (s : Perm 4) (js : J ≤ L s) :
    ∃ a,∀ g : Perm 4,J ≤ L g → g a = s a := by
  let t : Fin 5 → Dual ℝ J := fun i =>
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

theorem shared (σ : I → Perm 4) (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (J : Submodule ℝ (Pair 4)) (k : 3 ≤ finrank ℝ J) (A : Finset I)
    (h : ∀ i ∈ A,J ≤ L (σ i)) : A.card ≤ d-1 := by
  rcases A.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨a,p⟩ := singleton J k (σ i) (h i hi)
  exact (card_le_card (show A ⊆ univ.filter fun j => σ j a=σ i a from
    fun j hj => mem_filter.mpr ⟨mem_univ _,p _ (h j hj)⟩)).trans (edge _ _)

theorem bounds (X Y : Side n d) (s : Perm n) (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) :
    dim X Y ≤ rank X Y s + n ∧ rank X Y s ≤ n := by
  have z := intersect X Y s
  have k := dimK X Y cx
  have m := Submodule.finrank_mono (show (K X Y ⊓ L s : Submodule ℝ (Pair n)) ≤ K X Y from inf_le_left)
  have le : rank X Y s ≤ n := by
    unfold rank line
    rw [←lift_span (trim_eq _ (diff_sum X Y s cx cy))]
    simpa using finrank_range_le_card (R:=ℝ) (trim (diff X Y s))
  exact ⟨by omega,le⟩
end P50

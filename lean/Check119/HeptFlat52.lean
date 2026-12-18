import Check119.Hept52Base
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HeptFlat52
open Hept52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}


theorem image_size (J : Submodule ℝ (Pair 6)) (s : Perm 6) (js : J ≤ L s) :
    finrank ℝ J ≤ (univ.image (fun i : Fin 7 => fun x : J => x.val.1 i)).card := by
  let t : Fin 7 → Dual ℝ J := fun i =>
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
  have q : (D.image (fun f : Dual ℝ J => (f : J → ℝ))).card = D.card :=
    card_image_of_injective _ (fun _ _ h => LinearMap.ext (congrFun h))
  rw [←q] at b
  unfold D at b
  rw [image_image] at b
  exact b

theorem singleton {A : Type} (t : Fin 7 → A)
    (h : 4 ≤ (univ.image t).card ∨ (3 ≤ (univ.image t).card ∧
      ∃ z,(univ.filter fun i => t i=z).card≥4)) : ∃ i,∀ j,t j=t i → j=i := by
  by_contra! no
  let S := univ.image t
  let f (a : A) := (univ.filter fun i => t i=a).card
  have sum : ∑ a ∈ S,f a = 7 :=
    (card_eq_sum_card_fiberwise (show Set.MapsTo t (univ : Finset (Fin 7)) S
       from fun i hi => mem_image_of_mem _ hi)).symm.trans (by simp)
  have lo (s : Finset A) (ss : s ⊆ S) : 2*s.card ≤ ∑ a ∈ s,f a := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp (ss ha)
    obtain ⟨j,eq,ne⟩ := no i
    exact one_lt_card_iff_nontrivial.mpr ⟨j,by simp [eq],i,by simp,ne⟩
  rcases h with h | ⟨h,z,hz⟩
  · have e := lo S (Subset.rfl)
    change 4 ≤ S.card at h
    omega
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 4).trans_le hz)
  have m : z ∈ S := mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩
  have q := lo (S.erase z) (erase_subset _ _)
  rw [card_erase_of_mem m] at q
  rw [←sum_erase_add _ _ m] at sum
  change 3 ≤ S.card at h
  change 4 ≤ f z at hz
  omega

theorem fixed (J : Submodule ℝ (Pair 6)) (s : Perm 6) (js : J ≤ L s)
    (a : Fin 7) (only : ∀ j : Fin 7,(∀ x ∈ J,x.1 j=x.1 a) → j=a)
    (g : Perm 6) (jg : J ≤ L g) : g a=s a := by
  apply s.symm_apply_eq.mp
  apply only
  intro x hx
  rw [(graph _ _).mp (js hx),Equiv.apply_symm_apply,(graph _ _).mp (jg hx) a]

theorem shared (σ : I → Perm 6) (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (J : Submodule ℝ (Pair 6)) (k : 4 ≤ finrank ℝ J) (S : Finset I)
    (h : ∀ i ∈ S,J ≤ L (σ i)) : S.card ≤ d-1 := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨a,p⟩ := singleton _ (Or.inl (k.trans (image_size J (σ i) (h i hi))))
  have u := fixed J (σ i) (h i hi) a (fun j m => p j (funext fun x => m x.val x.property))
  exact (card_le_card (show S ⊆ univ.filter fun j => σ j a=σ i a from
    fun j hj => mem_filter.mpr ⟨mem_univ _,u _ (h j hj)⟩)).trans (edge _ _)

end
end HeptFlat52
#print axioms HeptFlat52.image_size
#print axioms HeptFlat52.singleton
#print axioms HeptFlat52.fixed
#print axioms HeptFlat52.shared

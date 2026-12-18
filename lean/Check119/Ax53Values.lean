import Check119.Ax53Basic
set_option maxHeartbeats 1000000
namespace Seven53.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem valuesSmall (g h : P50.Perm 6) (dis : ∀ i,g i≠h i) (f : Module.Dual ℝ (Vec d))
    (zero : ∀ x ∈ Plane X Y g h,f x=0) :
    (univ.image (fun j => f (X 0 - Y j))).card ≤ 3 := by
  obtain ⟨s,hx⟩ := (idx_surj (g⁻¹*h)).hasRightInverse
  let F := fun u => f (X 0 - X (s u))
  have sub : (univ.image (fun j => f (X 0 - Y j))) ⊆ univ.image F := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,rfl⟩ := g.surjective j
    refine mem_image.mpr ⟨idx (g⁻¹*h) i,mem_univ _,?_⟩
    have p := (Plane X Y g h).add_mem (across X Y g h (hx (idx (g⁻¹*h) i)))
      (mem_sup_left (step_in X Y g i))
    rw [sub_add_sub_cancel] at p
    have e := zero _ p
    rw [map_sub,sub_eq_zero] at e
    simp only [F,map_sub,e]
  exact (card_le_card sub).trans (card_image_le.trans (by simpa only [card_univ] using smallPair g h dis))

theorem tiny (S : Finset ℝ) (small : S.card ≤ 3) (z : 0 ∈ S) (u : 1 ∈ S) :
    ∃ s : ℝ,∀ x ∈ S,x=0 ∨ x=1 ∨ x=s := by
  let T := (S.erase 0).erase 1
  have t : 1 ∈ S.erase 0 := mem_erase.mpr ⟨one_ne_zero,u⟩
  have low : T.card ≤ 1 := by
    unfold T
    rw [card_erase_of_mem t,card_erase_of_mem z]
    omega
  rcases T.eq_empty_or_nonempty with e|⟨s,hs⟩
  · refine ⟨0,fun x hx => ?_⟩
    by_contra! h
    have q : x ∈ T := mem_erase.mpr ⟨h.2.1,mem_erase.mpr ⟨h.1,hx⟩⟩
    simp [e] at q
  refine ⟨s,fun x hx => ?_⟩
  by_contra! h
  exact h.2.2 (card_le_one.mp low x (mem_erase.mpr ⟨h.2.1,mem_erase.mpr ⟨h.1,hx⟩⟩) s hs)

theorem unitSpan (c : Case v X Y σ) (t : P50.rank X Y l=1) :
    span ℝ {diff X Y l 0} = line X Y l := by
  have nz : diff X Y l 0 ≠ 0 := sub_ne_zero.mpr (c.off _ _)
  exact eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr (step_in _ _ _ 0))
    ((finrank_span_singleton nz).trans t.symm)

theorem coordinate (c : Case v X Y σ) (dis : ∀ i,g i≠h i)
    (t : P50.rank X Y l=1) (out : ¬ line X Y l ≤ Plane X Y g h) :
    ∃ (f : Module.Dual ℝ (Vec d)) (s : ℝ),
      (∀ x ∈ Plane X Y g h,f x=0) ∧ f (diff X Y l 0)=1 ∧
      (∀ j,f (X 0-Y j)=0 ∨ f (X 0-Y j)=1 ∨ f (X 0-Y j)=s) := by
  have nx : diff X Y l 0 ∉ Plane X Y g h := fun m =>
    out ((c.unitSpan t).ge.trans ((span_singleton_le_iff_mem _ _).mpr m))
  obtain ⟨φ,n,z⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nx inferInstance
  let f := (φ (diff X Y l 0))⁻¹ • φ
  have zero (x) (m : x ∈ Plane X Y g h) : f x=0 := by
    have u : φ x = 0 := z.le (show φ x ∈ (Plane X Y g h).map φ from ⟨x,m,rfl⟩)
    simp [f,u]
  have unit : f (diff X Y l 0)=1 := inv_mul_cancel₀ n
  obtain ⟨s,w⟩ := tiny _ (valuesSmall g h dis f zero)
    (mem_image.mpr ⟨g 0,mem_univ _,zero _ (mem_sup_left (step_in _ _ _ 0))⟩)
    (mem_image.mpr ⟨l 0,mem_univ _,unit⟩)
  exact ⟨f,s,zero,unit,fun j => w _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
theorem contains (X Y : Side 6 d) (g : P50.Perm 6) : line X Y g ≤ hull X Y := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact sub_mem (subset_span (Or.inl (Set.mem_range_self _)))
    (subset_span (Or.inr (Set.mem_range_self _)))

end
end Seven53.Case

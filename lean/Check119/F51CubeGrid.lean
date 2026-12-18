import Check119.P50Shared
import Check119.P50Cancel
namespace F51Cube
open P50 Finset
noncomputable section

abbrev Coord := Fin 3
abbrev Point := Coord → ℝ
abbrev Cloud (n : ℕ) := Fin n → Point
def Grid {n : ℕ} (X Y : Cloud n) :=
  ∀ c : Coord, ∃ σ : Equiv.Perm (Fin n), ∀ i k, k≠c → X i k = Y (σ i) k
def vals {n : ℕ} (X : Cloud n) (c : Coord) := univ.image (fun i => X i c)

theorem others (c : Coord) : ∃ a b : Coord, a≠c ∧ b≠c ∧ a≠b := by
  revert c
  decide

variable {n : ℕ} {X Y : Cloud n}

theorem Grid.cancel {A B : Cloud (n+1)} (g : Grid A B) {i j} (h : A i=B j) :
    Grid (tail i A) (tail j B) := by
  intro c
  let f : Point → Point := fun x k => if k=c then 0 else x k
  obtain ⟨σ,e⟩ := g c
  have s : Same (f ∘ A) (f ∘ B) := by
    refine ⟨σ,fun u => funext fun k => ?_⟩
    by_cases t : k=c
    · simp [f,t]
    simp [f,t,e u k t]
  obtain ⟨p,z⟩ := (P50.cancel i j (show (f ∘ A) i=(f ∘ B) j by simp [h])).mp s
  refine ⟨p,fun u k t => ?_⟩
  have a : f (tail i A u) = f (tail j B (p u)) := z u
  simpa [f,t] using congrFun a k

theorem Grid.in_vals (g : Grid X Y) (c : Coord) (j) : Y j c ∈ vals X c := by
  obtain ⟨a,_,e,_⟩ := others c
  obtain ⟨σ,t⟩ := g a
  obtain ⟨i,rfl⟩ := σ.surjective j
  exact mem_image.mpr ⟨i,mem_univ _,t i c e.symm⟩

theorem Grid.no_single (g : Grid X Y) (off : ∀ i j, X i≠Y j) (c : Coord) :
    (vals X c).card * 2 ≤ n := by
  obtain ⟨a,b,ac,bc,ab⟩ := others c
  obtain ⟨s,u⟩ := g a
  obtain ⟨t,v⟩ := g b
  let f := fun i => X i c
  have lb : (∑ _ ∈ vals X c, 2) ≤ ∑ r ∈ vals X c, (univ.filter (fun i => f i=r)).card := by
    apply sum_le_sum
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj⟩ := t.surjective (s i)
    have ne : i≠j := by
      rintro rfl
      apply off i (s i)
      funext k
      by_cases e : k=a
      · rw [e,←hj]; exact v i a ab
      exact u i k e
    have eq : f j = f i := by unfold f;rw [v j c bc.symm,hj,←u i c ac.symm]
    exact one_lt_card_iff_nontrivial.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩,j,mem_filter.mpr ⟨mem_univ j,eq⟩,ne⟩
  have e : Set.MapsTo f (univ : Finset (Fin n)) (vals X c) := fun i hi => mem_image_of_mem _ hi
  rw [←card_eq_sum_card_fiberwise e,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at lb
  exact lb

theorem Grid.small (g : Grid X Y) (hn : n ≤ 3) : Same X Y := by
  induction n with
  | zero => exact ⟨Equiv.refl _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases h : ∃ i j, X i=Y j
    · obtain ⟨i,j,e⟩ := h
      exact (P50.cancel i j e).mpr (ih (g.cancel e) (by omega))
    push Not at h
    exfalso
    apply h 0 0
    funext c
    have a := g.no_single h c
    exact card_le_one.mp (by omega : (vals X c).card ≤ 1) _ (mem_image_of_mem _ (mem_univ 0))
      _ (g.in_vals c 0)

theorem Grid.four {A B : Cloud 4} (g : Grid A B) (bad : ¬Same A B) : ∀ i j, A i≠B j := by
  intro i j e
  exact bad ((P50.cancel i j e).mpr ((g.cancel e).small le_rfl))

end
end F51Cube
#print axioms F51Cube.others
#print axioms F51Cube.Grid.cancel
#print axioms F51Cube.Grid.in_vals
#print axioms F51Cube.Grid.no_single
#print axioms F51Cube.Grid.small
#print axioms F51Cube.Grid.four

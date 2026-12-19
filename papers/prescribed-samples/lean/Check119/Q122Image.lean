import Check119.Q122Pivot
namespace Q122
open Cube122 Module Finset Algebra Tri119
noncomputable section
variable {d : ℕ} (X Y : S → Space d)
abbrev Img := LinearMap.range (pairMap X Y)
def leftF : Four (Img X Y) := fun a =>
  { toFun := fun z => z.val.1 a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
def rightF : Four (Img X Y) := fun a =>
  { toFun := fun z => z.val.2 a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
def col (j : Fin d) : Img X Y := (pairMap X Y).rangeRestrict (Pi.single j 1)
def entries : Dual ℝ (Img X Y) →ₗ[ℝ] Space d := LinearMap.pi (fun j =>
  (Module.evalEquiv ℝ _ (col X Y j)))

theorem inj_entries : Function.Injective (entries X Y) := by
  intro f g h
  ext z
  obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict (pairMap X Y)) z
  have e : x = ∑ j,x j • (Pi.single j (1:ℝ) : Space d) := by
    funext k;simp [sum_apply,Pi.single_apply]
  rw [e,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,map_smul,map_smul]
  exact congrArg (fun t : ℝ => x j • t) (congrFun h j)

theorem lentry (a : S) (j : Fin d) : leftF X Y a (col X Y j) = X a j := by
  change (Pi.single j (1:ℝ) : Space d) ⬝ᵥ X a = _
  simp [dotProduct,Pi.single_apply,ite_mul]
theorem rentry (a : S) (j : Fin d) : rightF X Y a (col X Y j) = Y a j := by
  change (Pi.single j (1:ℝ) : Space d) ⬝ᵥ Y a = _
  simp [dotProduct,Pi.single_apply,ite_mul]

theorem centered (cx : ∑ a,X a=0) (cy : ∑ a,Y a=0) :
    (∑ a,leftF X Y a)=0 ∧ (∑ a,rightF X Y a)=0 ∧ joint (leftF X Y) (rightF X Y) := by
  refine ⟨inj_entries X Y ?_,inj_entries X Y ?_,fun z h k => Subtype.ext
    (Prod.ext (funext h) (funext k))⟩
  · rw [map_sum,map_zero]
    simp_rw [show ∀ a,entries X Y (leftF X Y a) = X a from fun a => funext (lentry X Y a)]
    exact cx
  · rw [map_sum,map_zero]
    simp_rw [show ∀ a,entries X Y (rightF X Y a) = Y a from fun a => funext (rentry X Y a)]
    exact cy

theorem dim (s : Equiv.Perm S) :
    finrank ℝ (Submodule.span ℝ (Set.range (delta4 (leftF X Y) (rightF X Y) s))) =
      finrank ℝ (line X Y s) := by
  let f := delta4 (leftF X Y) (rightF X Y) s
  have h := (Submodule.equivMapOfInjective _ (inj_entries X Y)
    (Submodule.span ℝ (Set.range f))).finrank_eq
  rw [Submodule.map_span,←Set.range_comp] at h
  have e : entries X Y ∘ f = fun a => Y (s a) - X a := by
    funext a j
    change rightF X Y (s a) (col X Y j) - leftF X Y a (col X Y j) = _
    rw [lentry,rentry];rfl
  rw [e] at h
  exact h

theorem isotropic (cx : ∑ a,X a=0) (cy : ∑ a,Y a=0)
    (sq : ∀ w : Space d,(∑ i,(pairing d w (X i))^2)=∑ i,(pairing d w (Y i))^2) :
    finrank ℝ (Img X Y) ≤ 3 ∧ (finrank ℝ (Img X Y) = 3 →
    FieldCost (leftF X Y) (rightF X Y) 3 3) := by
  obtain ⟨a,b,c⟩ := centered X Y cx cy
  apply iso _ _ a b c
  rintro ⟨_,w,rfl⟩
  exact sq w
end
end Q122
#print axioms Q122.dim
#print axioms Q122.isotropic

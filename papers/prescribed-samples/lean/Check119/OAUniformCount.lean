import Check119.OAUniformLift
import Mathlib.Data.Fintype.BigOperators

open Finset Function
namespace OAUniform119

variable {I U Z Q R D : Type} [DecidableEq I] [Fintype U] [Fintype Z]
    [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [DecidableEq D] [AddGroup D]

def output (code : U → I → Q) (b : I → Q)
    (mask : Z → I → D) (F : Z → R → D) (slot : U → I → R) (φ : I → Q → D)
    (w : U × Z) := row code b mask F slot φ w.1 w.2

variable (T : Finset I) (code : U → I → Q) (b : I → Q)
    (mask : Z → I → D) (F : Z → R → D) (slot : U → I → R) (φ : I → Q → D)
    (hc : UniformOn T code) (hF : Conditional T mask F) (hs : DistinctSlots code b slot)
    (hφ : Balanced b φ)

include hc hF hs hφ in
theorem pattern_perm (a c : ↥T → D) :
    let y := project T (output code b mask F slot φ)
    ∃ π : Equiv.Perm (U × Z), ∀ w, project T mask (π w).2 = project T mask w.2 ∧
      (y w = a ↔ y (π w) = c) := by
  intro y
  obtain ⟨π,hπ⟩ := row_lift T code b mask F slot φ hc hF hs hφ (fun j => -a j + c j)
  refine ⟨π,fun w => ⟨funext (fun j => (hπ w j).1),?_⟩⟩
  have eq (j) : y (π w) j = y w j + (-a j + c j) := (hπ w j).2
  constructor
  · intro e
    funext j
    rw [eq,e,add_neg_cancel_left]
  · intro e
    funext j
    apply add_right_cancel (b := -a j + c j)
    rw [← eq,e,add_neg_cancel_left]

include hc hF hs hφ in
theorem conditional_uniform (m a c : ↥T → D) :
    let G (w : U × Z) := (project T mask w.2,project T (output code b mask F slot φ) w)
    count G (m,a) = count G (m,c) := by
  intro G
  obtain ⟨π,hπ⟩ := pattern_perm T code b mask F slot φ hc hF hs hφ a c
  apply card_equiv π
  intro w
  simp only [mem_filter,mem_univ,G,Prod.mk.injEq,(hπ w).1,(hπ w).2]

include hc hF hs hφ in
theorem output_uniform : UniformOn T (output code b mask F slot φ) := by
  intro a c
  obtain ⟨π,hπ⟩ := pattern_perm T code b mask F slot φ hc hF hs hφ a c
  apply card_equiv π
  intro w
  simp only [mem_filter,mem_univ,true_and]
  exact (hπ w).2

variable [Fintype D]

omit [AddGroup D] in
theorem projection_count {X : Type} [Fintype X] (g : X → I → D) (h : UniformOn T g)
    (a : ↥T → D) :
    Fintype.card D ^ T.card * count (project T g) a = Fintype.card X := by
  have e := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := project T g)
    (fun _ _ => mem_univ _)
  change univ.card = ∑ z, count (project T g) z at e
  rw [card_univ,sum_congr rfl (fun z _ => h z a),sum_const,card_univ,
    Fintype.card_fun,Fintype.card_coe] at e
  exact e.symm

include hc hF hs hφ in
theorem exact_count (a : ↥T → D) :
    Fintype.card D ^ T.card * count (project T (output code b mask F slot φ)) a =
      Fintype.card U * Fintype.card Z := by
  rw [projection_count T _ (output_uniform T code b mask F slot φ hc hF hs hφ),Fintype.card_prod]

/-- Every test of t columns has the exact prescribed multiplicity. -/
theorem strength (t : ℕ)
    (hcode : ∀ J : Finset I, J.card = t → UniformOn J code)
    (hseed : ∀ J : Finset I, J.card = t → Conditional J mask F)
    (hslot : DistinctSlots code b slot) (hmap : Balanced b φ)
    (J : Finset I) (hJ : J.card = t) (a : ↥J → D) :
    count (project J (output code b mask F slot φ)) a =
      Fintype.card U * Fintype.card Z / (Fintype.card D ^ t) := by
  have exact' := exact_count J code b mask F slot φ (hcode J hJ) (hseed J hJ) hslot hmap a
  rw [hJ] at exact'
  exact (Nat.div_eq_of_eq_mul_right (Nat.pow_pos Fintype.card_pos) exact'.symm).symm

end OAUniform119
#print axioms OAUniform119.pattern_perm
#print axioms OAUniform119.conditional_uniform
#print axioms OAUniform119.output_uniform
#print axioms OAUniform119.projection_count
#print axioms OAUniform119.exact_count
#print axioms OAUniform119.strength

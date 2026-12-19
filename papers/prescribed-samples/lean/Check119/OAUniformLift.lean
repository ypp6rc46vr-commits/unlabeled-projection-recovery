import Check119.OAUniform
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset Function
namespace OAUniform119

variable {I U Z Q D R X Y : Type}

def count [Fintype X] [DecidableEq Y] (f : X → Y) (y : Y) :=
  (univ.filter fun x => f x = y).card

def project (T : Finset I) (f : X → I → Y) (x : X) (i : ↥T) := f x i.val

def UniformOn [Fintype X] [DecidableEq I] [DecidableEq Y]
    (T : Finset I) (f : X → I → Y) :=
  ∀ a b, count (project T f) a = count (project T f) b

/-- Conditional uniformity imposes no positivity or uniformity on the mask;
    unattained patterns contribute zero counts on both sides. -/
def Conditional [Fintype Z] [DecidableEq I] [DecidableEq D] [Fintype R] [DecidableEq R]
    (T : Finset I) (mask : Z → I → D) (F : Z → R → D) :=
  ∀ (m : ↥T → D) (a b : R → D),
    count (fun z => (project T mask z,F z)) (m,a) =
    count (fun z => (project T mask z,F z)) (m,b)

def DistinctSlots (code : U → I → Q) (b : I → Q) (slot : U → I → R) :=
  ∀ u i j, code u i = b i → code u j = b j → slot u i = slot u j → i = j

theorem lift_perm [Fintype X] [DecidableEq Y] (f : X → Y) (τ : Equiv.Perm Y)
    (h : ∀ y, count f y = count f (τ y)) :
    ∃ π : Equiv.Perm X, ∀ x, f (π x) = τ (f x) := by
  let e (y : Y) : {x // f x = y} ≃ {x // f x = τ y} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact h y)
  let π := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongr τ e).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨π,fun x => (e (f x) ⟨x,rfl⟩).property⟩

theorem transport [Finite R] (f g : X → R) (hf : Injective f) (hg : Injective g) :
    ∃ π : Equiv.Perm R, ∀ x, π (f x) = g x := by
  classical
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype,fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f x) (show f x ∈ Set.range f from ⟨x,rfl⟩)]
  simp [e]

variable [Fintype Q] [DecidableEq Q] [DecidableEq D] [AddGroup D]

theorem balanced_lift (b : I → Q) (φ : I → Q → D) (hφ : Balanced b φ) (i : I) (d : D) :
    ∃ π : Equiv.Perm Q, ∀ q,
      (π q = b i ↔ q = b i) ∧ (q ≠ b i → φ i (π q) = φ i q + d) := by
  let L (q : Q) : Option D := if q = b i then none else some (φ i q)
  let τ := (Equiv.addRight d).optionCongr
  have cov (a : D) : count L (some a) = (univ.filter (fun q => q ≠ b i ∧ φ i q = a)).card := by
    unfold count
    congr 1
    apply filter_congr
    intro q _
    by_cases e : q = b i <;> simp [L,e]
  obtain ⟨π,hπ⟩ := lift_perm L τ (by
    rintro (_|a)
    · rfl
    · change count L (some a) = count L (some (a+d))
      rw [cov,cov,hφ i a (a+d)])
  refine ⟨π,fun q => ?_⟩
  have e := hπ q
  by_cases h : q = b i <;> by_cases k : π q = b i <;>
    simp [L,τ,h,k] at e ⊢ <;> exact e

variable [Fintype U] [DecidableEq I]

theorem code_lift (T : Finset I) (code : U → I → Q) (b : I → Q) (φ : I → Q → D)
    (hc : UniformOn T code) (hφ : Balanced b φ) (d : ↥T → D) :
    ∃ π : Equiv.Perm U, ∀ u (j : ↥T),
      (code (π u) j.val = b j.val ↔ code u j.val = b j.val) ∧
      (code u j.val ≠ b j.val → φ j.val (code (π u) j.val) = φ j.val (code u j.val) + d j) := by
  choose ρ hρ using fun j : ↥T => balanced_lift b φ hφ j.val (d j)
  let τ : Equiv.Perm (↥T → Q) := Equiv.piCongrRight ρ
  obtain ⟨π,hπ⟩ := lift_perm (project T code) τ (fun a => hc a _)
  refine ⟨π,fun u j => ?_⟩
  have eq : code (π u) j.val = ρ j (code u j.val) := congrFun (hπ u) j
  rw [eq]
  exact hρ j _

omit [DecidableEq D] in
theorem fresh [Finite R] (src dst : X → R) (hs : Injective src) (hd : Injective dst)
    (d : X → D) : ∃ τ : Equiv.Perm (R → D), ∀ y x, τ y (dst x) = y (src x) + d x := by
  classical
  obtain ⟨e,he⟩ := transport src dst hs hd
  let δ := Function.extend src d (fun _ => 0)
  let a : Equiv.Perm (R → D) := Equiv.piCongrRight (fun j => Equiv.addRight (δ j))
  refine ⟨a.trans (e.arrowCongr (Equiv.refl D)),fun y x => ?_⟩
  change y (e.symm (dst x)) + δ (e.symm (dst x)) = _
  rw [← he,e.symm_apply_apply,show δ (src x) = d x from hs.extend_apply _ _ _]

variable [Fintype R] [DecidableEq R] [Fintype Z]

omit [Fintype Q] [DecidableEq Q] [Fintype U] in
theorem seed_lift (T : Finset I) (code : U → I → Q) (b : I → Q)
    (mask : Z → I → D) (F : Z → R → D) (slot : U → I → R)
    (hc : Conditional T mask F) (hs : DistinctSlots code b slot)
    (u v : U) (he : ∀ j : ↥T, code u j.val = b j.val → code v j.val = b j.val)
    (d : ↥T → D) :
    ∃ ρ : Equiv.Perm Z, ∀ z (j : ↥T), mask (ρ z) j.val = mask z j.val ∧
      (code u j.val = b j.val → F (ρ z) (slot v j.val) = F z (slot u j.val) + d j) := by
  let X := {j : ↥T // code u j.val = b j.val}
  let src (j : X) := slot u j.val.val
  let dst (j : X) := slot v j.val.val
  have hsrc : Injective src := fun i j e =>
    Subtype.ext (Subtype.ext (hs u _ _ i.property j.property e))
  have hdst : Injective dst := fun i j e =>
    Subtype.ext (Subtype.ext (hs v _ _ (he _ i.property) (he _ j.property) e))
  obtain ⟨τ,hτ⟩ := fresh src dst hsrc hdst (fun j => d j.val)
  let f := fun z => (project T mask z,F z)
  let α := (Equiv.refl (↥T → D)).prodCongr τ
  obtain ⟨ρ,hρ⟩ := lift_perm f α (fun y => hc y.1 y.2 (τ y.2))
  refine ⟨ρ,fun z j => ⟨congrFun (congrArg Prod.fst (hρ z)) j,fun hj => ?_⟩⟩
  have eq : F (ρ z) = τ (F z) := congrArg Prod.snd (hρ z)
  rw [eq]
  exact hτ (F z) ⟨j,hj⟩

/-- A translation of any test word lifts to a permutation of the actual
    row indices. The tested masks are preserved throughout the bijection. -/
theorem row_lift (T : Finset I) (code : U → I → Q) (b : I → Q)
    (mask : Z → I → D) (F : Z → R → D) (slot : U → I → R) (φ : I → Q → D)
    (hc : UniformOn T code) (hF : Conditional T mask F) (hs : DistinctSlots code b slot)
    (hφ : Balanced b φ) (d : ↥T → D) :
    let y (w : U × Z) := row code b mask F slot φ w.1 w.2
    ∃ π : Equiv.Perm (U × Z), ∀ w (j : ↥T), mask (π w).2 j.val = mask w.2 j.val ∧
      y (π w) j.val = y w j.val + d j := by
  intro y
  obtain ⟨τ,hτ⟩ := code_lift T code b φ hc hφ d
  choose ρ hρ using fun u => seed_lift T code b mask F slot hF hs u (τ u)
    (fun j => (hτ u j).1.mpr) d
  refine ⟨Equiv.prodShear τ ρ,?_⟩
  rintro ⟨u,z⟩ j
  obtain ⟨hm,hr⟩ := hρ u z j
  refine ⟨hm,?_⟩
  change row code b mask F slot φ (τ u) (ρ u z) j.val =
    row code b mask F slot φ u z j.val + d j
  unfold row
  rw [hm,add_assoc]
  by_cases h : code u j.val = b j.val
  · rw [if_pos ((hτ u j).1.mpr h),if_pos h,hr h]
  · rw [if_neg ((hτ u j).1.not.mpr h),if_neg h,(hτ u j).2 h]

end OAUniform119

#print axioms OAUniform119.lift_perm
#print axioms OAUniform119.transport
#print axioms OAUniform119.balanced_lift
#print axioms OAUniform119.code_lift
#print axioms OAUniform119.fresh
#print axioms OAUniform119.seed_lift
#print axioms OAUniform119.row_lift

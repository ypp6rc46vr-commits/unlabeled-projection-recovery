import Check119.OAUniformCount
open Finset Function OAUniform119
namespace OATransferMargin119

variable {I U Z B Q D : Type}

/-- Row indices are retained even when some input words are equal. -/
def output [Add D] (X : U → I → D) (c : U → Z → B → Q) (period : I → B)
    (f : I → Q → D) (p : U × Z) (j : I) : D := X p.1 j + f j (c p.1 p.2 (period j))

/-- Equality of the projected laws across row indices, allowing zero masses. -/
def SameLaw [Fintype Z] [DecidableEq B] [DecidableEq Q] (T : Finset B)
    (c : U → Z → B → Q) :=
  ∀ i i' a, count (project T (c i)) a = count (project T (c i')) a

theorem match_law [Fintype Z] [DecidableEq Q] (f g : Z → Q)
    (h : ∀ a,count f a = count g a) :
    ∃ ρ : Equiv.Perm Z, ∀ z, g (ρ z) = f z := by
  let e (a : Q) : {z // f z = a} ≃ {z // g z = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact h a)
  let ρ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨ρ,fun z => (e (f z) ⟨z,rfl⟩).property⟩

variable [Fintype U] [Fintype Z] [DecidableEq I] [DecidableEq B] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D]
  (X : U → I → D) (c : U → Z → B → Q) (period : I → B) (f : I → Q → D)

theorem projected_uniform (J : Finset I) (hu : UniformOn J X) (hc : SameLaw (J.image period) c) :
    UniformOn J (output X c period f) := by
  intro a b
  let d := b-a
  obtain ⟨π,hπ⟩ := lift_perm (project J X) (Equiv.addRight d)
    (fun z => hu z (z+d))
  let T := J.image period
  choose ρ hρ using fun i => match_law (project T (c i)) (project T (c (π i))) (hc i (π i))
  let τ : Equiv.Perm (U × Z) :=
    { toFun := fun p => (π p.1,ρ p.1 p.2)
      invFun := fun p => (π.symm p.1,(ρ (π.symm p.1)).symm p.2)
      left_inv := by rintro ⟨i,z⟩; simp
      right_inv := by rintro ⟨i,z⟩; simp }
  let Y := project J (output X c period f)
  have e (p : U × Z) : Y (τ p) = Y p + d := by
    obtain ⟨i,z⟩ := p
    funext j
    have eq : c (π i) (ρ i z) (period j) = c i z (period j) :=
      congrFun (hρ i z) ⟨period j,mem_image_of_mem period j.property⟩
    have shift : X (π i) j = X i j + d j := congrFun (hπ i) j
    change X (π i) j + f j (c (π i) (ρ i z) (period j)) =
      X i j + f j (c i z (period j)) + d j
    rw [eq,shift,add_right_comm]
  apply card_equiv τ
  intro p
  simp only [mem_filter,mem_univ,true_and]
  change Y p = a ↔ Y (τ p) = b
  rw [e,← add_left_inj d,show a+d = b from add_sub_cancel a b]

variable [Fintype D]

theorem exact_count (t : ℕ) (hu : ∀ J : Finset I,J.card = t → UniformOn J X)
    (hc : ∀ T : Finset B,T.card ≤ t → SameLaw T c)
    (J : Finset I) (hJ : J.card = t) (a : ↥J → D) :
    Fintype.card D ^ t * count (project J (output X c period f)) a =
      Fintype.card U * Fintype.card Z := by
  have law := hc (J.image period) (card_image_le.trans hJ.le)
  rw [← hJ,projection_count J _ (projected_uniform X c period f J (hu J hJ) law),Fintype.card_prod]

end OATransferMargin119
#print axioms OATransferMargin119.match_law
#print axioms OATransferMargin119.projected_uniform
#print axioms OATransferMargin119.exact_count

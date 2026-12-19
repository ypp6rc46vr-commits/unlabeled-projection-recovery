import Check119.OAUniformSeed
import Check119.OAUniformIndex

open Finset Function Matrix
namespace OAUniform119

/-- Arbitrary labels may be attached to the alphabet, even separately by column. -/
theorem relabel {I D L X : Type} [DecidableEq I] [DecidableEq D] [DecidableEq L]
    [Fintype X] (T : Finset I) (g : X → I → D) (e : I → D ≃ L) (a : ↥T → L) :
    count (project T (fun x i => e i (g x i))) a =
      count (project T g) (fun j => (e j.val).symm (a j)) := by
  apply card_equiv (Equiv.refl X)
  intro x
  simp only [mem_filter,mem_univ,true_and,Equiv.refl_apply,funext_iff,project]
  exact forall_congr' fun j => (e j.val).eq_symm_apply.symm

variable {I E H G B P Q : Type} [LinearOrder I] [Fintype I]
    [Fintype E] [DecidableEq E] [Fintype H] [Fintype G] [DecidableEq G] [Fintype B]
    [DecidableEq B] [Fintype P] [DecidableEq P] [Field Q] [Fintype Q] [DecidableEq Q]
    (K : P → Type) [∀ p, Field (K p)] [∀ p, Fintype (K p)] [∀ p, DecidableEq (K p)]

/-- The rank hypotheses needed for strength, with ordinal replacement slots,
arbitrary reuse of mask indices, and the manuscript's row multiplicity.
The row-rank condition on the mask block is only needed for distance. -/
theorem rank_strength (t : ℕ) (hE : Fintype.card E = 3*t) (hG : Fintype.card G = 18*t)
    (ht : t ≤ Fintype.card B) (M : Matrix H I Q) (α : E ↪ H)
    (last : H) (hlast : last ∉ Set.range α)
    (hc : ∀ J : Finset I, J.card = t →
      ((M.submatrix α id).submatrix id ((↑) : ↥J → I)).rank = t)
    (hk : ∀ J : Finset I, J.card = 8*t →
      (M.submatrix id ((↑) : ↥J → I)).rank = Fintype.card H)
    (A : ∀ p, Matrix G (B ⊕ Fin (8*t)) (K p)) (period : I → B)
    (hA : ∀ p (T : Finset B), T.card = t →
      ((A p).submatrix id (joint T)).rank = t + 8*t)
    (φ : I → Q → ∀ p, K p) (hφ : Balanced (M last) φ)
    (J : Finset I) (hJ : J.card = t) (a : ↥J → ∀ p, K p) :
    let code := encode (M.submatrix α id)
    let slot := ordinalSlot code (M last) (8*t) (outer_sep M α last hlast (8*t) hk).1
    let y := output code (M last) (masks K A period) (replacements K A) slot φ
    let n := Fintype.card (∀ p, K p)
    n^t * count (project J y) a = Fintype.card Q ^ (3*t) * n^(18*t) := by
  intro code slot y n
  have hcode : UniformOn J code := uniform_of_rank _ J ((hc J hJ).trans hJ.symm)
  have hseed := conditional_of_rank K A period t ht
    (fun p T hT => by simpa only [Fintype.card_fin] using hA p T hT) J hJ
  have hslot : DistinctSlots code (M last) slot := ordinal_distinct _ _ _ _
  have e := exact_count J code (M last) _ _ slot φ hcode hseed hslot hφ a
  rw [hJ,Fintype.card_fun,Fintype.card_fun,hE,hG] at e
  exact e

end OAUniform119
#print axioms OAUniform119.relabel
#print axioms OAUniform119.rank_strength

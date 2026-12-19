import Check119.OADistanceArray
import Check119.OAUniformSeed
import Check119.OAUniformIndex

open Finset OAUniform119
namespace OADistance119
variable {I H E G P B R Q : Type}
  [Fintype I] [DecidableEq I] [Fintype H] [Fintype E] [DecidableEq E]
  [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  [Field Q] [Fintype Q] [DecidableEq Q] (K : P → Type) [∀ p,Field (K p)]
  [∀ p,Fintype (K p)] [∀ p,DecidableEq (K p)]

def rowCount (n q t : ℕ) := n^(18*t) * q^(3*t)

/-- Main branch from the two outer and two seed rank tests.  The row
index is the product of the actual code and seed message spaces. -/
theorem main_of_rank {t : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (he : Fintype.card E = 3*t) (hg : Fintype.card G = 18*t)
    (hb : Fintype.card B = 128*t) (hr : Fintype.card R = 8*t)
    (M : Matrix H I Q) (α : E ↪ H) (last : H) (hlast : last ∉ Set.range α)
    (A : ∀ p, Matrix G (B ⊕ R) (K p))
    (hC : ∀ T : Finset I, T.card = t →
      ((M.submatrix α id).submatrix id ((↑) : ↥T → I)).rank = T.card)
    (hM : ∀ T : Finset I, T.card = 8*t →
      (M.submatrix id ((↑) : ↥T → I)).rank = Fintype.card H)
    (hA : ∀ p (T : Finset B), T.card = t →
      ((A p).submatrix id (joint T)).rank = t + Fintype.card R)
    (hB : ∀ p (T : Finset B), T.card = 112*t →
      ((A p).submatrix id (fun i : ↥T => Sum.inl i.val)).rank = Fintype.card G)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card (∀ p,K p))
    (hd : Fintype.card (∀ p,K p) ∣ Fintype.card Q - 1)
    (cut : (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)^32 <
      (Fintype.card (∀ p,K p))^(7*Fintype.card I))
    (e : I ≃ Fin (Fintype.card I)) (f : B ≃ Fin (128*t)) :
    ∃ (slot : (E → Q) → I → R) (φ : I → Q → ∀ p,K p),
      DistinctSlots (encode (M.submatrix α id)) (M last) slot ∧ Balanced (M last) φ ∧
      ArraySpec t (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)
        (OAUniform119.output (encode (M.submatrix α id)) (M last)
          (masks K A (cycle ht e f)) (replacements K A) slot φ) := by
  let code := encode (M.submatrix α id)
  have sep := outer_sep M α last hlast (8*t) hM
  obtain ⟨slot,hs⟩ := exists_slot (R := R) code (M last) (8*t) sep.1 hr.ge
  have hc : Separated code (M last) t :=
    ⟨fun u => (sep.1 u).le,fun u v h => (sep.2 u v h).le⟩
  have hz := cycle_mask ht e f (fun z j => block K A z (.inl j))
    (block_dist K A t hb hB) hm
  have card : Fintype.card ((E → Q) × (G → ∀ p,K p)) =
      rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,he,hg,rowCount,mul_comm]
  obtain ⟨φ,bal,spec⟩ := main_array code (M last) (masks K A (cycle ht e f))
    (replacements K A) slot ht hm hc hz
    (fun T hT => uniform_of_rank _ T (hC T hT))
    (conditional_of_rank K A (cycle ht e f) t (by omega) hA) hs hq hn hd card cut
  exact ⟨slot,φ,hs,bal,spec⟩

end OADistance119
#print axioms OADistance119.main_of_rank

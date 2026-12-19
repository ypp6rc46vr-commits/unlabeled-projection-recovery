import Check119.OASelected
import Check119.OAIntRun
import Check119.OACost

namespace OAExecutable119
open OAUniform119 OADistance119 OARankStep119 OAEnumerate119 OAIntCoeff119 Finset

variable {m t : ℕ}
def last (ht : 1 ≤ t) : Fin (4*t) := ⟨4*t-1,by omega⟩

theorem last_free (ht : 1 ≤ t) : last ht ∉ Set.range (prefixRows t) := by
  rintro ⟨i,hi⟩
  have h : i.val = 4*t - 1 := congrArg Fin.val hi
  omega

variable {P Q : Type} [Fintype P] [DecidableEq P]
  (K : P → Type) [∀ p,Field (K p)] [∀ p,Fintype (K p)] [∀ p,DecidableEq (K p)]
  [Field Q] [Fintype Q] [DecidableEq Q]
  (eq : Q ≃ Fin (Fintype.card Q)) (ek : ∀ p, K p ≃ Fin (Fintype.card (K p)))
  (ed : (∀ p,K p) ≃ Fin (Fintype.card (∀ p,K p)))
  (hd : Fintype.card (∀ p,K p) ∣ Fintype.card Q - 1)
abbrev Source (Q : Type) (K : P → Type) (t : ℕ) :=
  (Fin (3*t) → Q) × (Fin (18*t) → ∀ p,K p)

def build (ht : 1 ≤ t) (M : OuterM t m Q) (A : ∀ p,SeedM t (K p))
    (hm : ∀ T : Finset (Fin m), T.card = 8*t →
      (M.submatrix id ((↑) : ↥T → Fin m)).rank = Fintype.card (Fin (4*t))) :
    Eval (Source Q K t → Fin m → ∀ p,K p) :=
  let iE := finCongr (Fintype.card_fin m).symm
  let code := encode (M.submatrix (prefixRows t) id)
  let b := M (last ht)
  let slot := ordinalSlot code b (8*t) (outer_sep M (prefixRows t) (last ht) (last_free ht) (8*t) hm).1
  let mask := masks K A (cycle ht iE (Equiv.refl _))
  let f := runMap b code mask iE eq ed hd
  ⟨OAUniform119.output code b mask (replacements K A) slot f.val,f.ops,f.peak⟩

theorem build_spec (ht : 1 ≤ t) (hm : 256*t ≤ m)
    (M : OuterM t m Q) (A : ∀ p,SeedM t (K p))
    (hC : ∀ T : Finset (Fin m), T.card = t →
       ((M.submatrix (prefixRows t) id).submatrix id ((↑) : ↥T → Fin m)).rank = T.card)
    (hM : ∀ T : Finset (Fin m), T.card = 8*t →
      (M.submatrix id ((↑) : ↥T → Fin m)).rank = Fintype.card (Fin (4*t)))
    (hA : ∀ p (T : Finset (Fin (128*t))), T.card = t →
       ((A p).submatrix id (joint T)).rank = t + Fintype.card (Fin (8*t)))
    (hB : ∀ p (T : Finset (Fin (128*t))), T.card = 112*t →
       ((A p).submatrix id (fun i : ↥T => Sum.inl i.val)).rank = Fintype.card (Fin (18*t)))
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card (∀ p,K p))
    (cut : (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)^32 <
      (Fintype.card (∀ p,K p))^(7*m)) :
    let z := build K eq ed hd ht M A hM
    let s := rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t
    ArraySpec t s z.val ∧ z.ops ≤ work (m*s) ∧ z.peak.size ≤ bits (m*s) := by
  let code := encode (M.submatrix (prefixRows t) id)
  let b := M (last ht)
  let iE := finCongr (Fintype.card_fin m).symm
  let f := Equiv.refl (Fin (128*t))
  have sep := outer_sep M (prefixRows t) (last ht) (last_free ht) (8*t) hM
  let slot := ordinalSlot code b (8*t) sep.1
  have hs := ordinal_distinct code b (8*t) sep.1
  have hc : Separated code b t :=
    ⟨fun u => (sep.1 u).le,fun u v h => (sep.2 u v h).le⟩
  have hz := cycle_mask ht iE f (fun z j => block K A z (.inl j))
    (block_dist K A t (Fintype.card_fin _) hB) (by rwa [Fintype.card_fin])
  have card : Fintype.card (Source Q K t) =
      rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,rowCount,mul_comm]
  obtain ⟨ns,qs,_⟩ := OACost119.lower t _ _ ht hn (by omega : 1 ≤ Fintype.card Q)
  have H := verified_map b code (masks K A (cycle ht iE f)) iE eq ed hd (replacements K A) slot
    ht (by rwa [Fintype.card_fin]) hc hz (fun T hT => uniform_of_rank _ T (hC T hT))
    (conditional_of_rank K A (cycle ht iE f) t (by rw [Fintype.card_fin]; omega) hA)
    hs hq hn (qs.trans_eq card.symm) (ns.trans_eq card.symm)
    (by rw [Fintype.card_fin]; exact (congrArg (fun s => s^32) card).trans_lt cut)
  dsimp only at H
  unfold Source at card
  rw [card,Fintype.card_fin] at H
  exact H

def construct (m t : ℕ) (ht : 1 ≤ t) (hm : 256*t ≤ m) (hq : 16*m^2 < Fintype.card Q*t^2) :=
  build K eq ed hd ht (selectedOuter eq m t) (fun p => selectedSeed (ek p) t)
    (checked_outer eq m t ht (by omega) hq).2.2

theorem main (m t : ℕ) (ht : 1 ≤ t) (hm : 256*t ≤ m) (hq : 16*m^2 < Fintype.card Q*t^2)
    (hn : 2 ≤ Fintype.card (∀ p,K p))
    (cut : (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)^32 <
      (Fintype.card (∀ p,K p))^(7*m)) :
    let z := construct K eq ek ed hd m t ht hm hq
    let s := rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t
    ArraySpec t s z.val ∧ z.ops ≤ work (m*s) ∧ z.peak.size ≤ bits (m*s) := by
  have high : 16 < Fintype.card Q := by
    by_contra! le
    exact hq.not_ge ((Nat.mul_le_mul_right _ le).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  exact build_spec K eq ed hd ht hm _ _ (checked_outer eq m t ht (by omega) hq).2.1
    (checked_outer eq m t ht (by omega) hq).2.2
    (fun p => (checked_seed (ek p) t ht).2.1) (fun p => (checked_seed (ek p) t ht).2.2)
    high hn cut

end OAExecutable119
#print axioms OAExecutable119.build_spec
#print axioms OAExecutable119.main

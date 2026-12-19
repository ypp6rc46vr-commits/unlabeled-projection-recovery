import Check119.StocBlockProduct
import Check119.OAStored
open OARankStep119 OARankDP119 OAEnumerate119 OAStored119 Finset Function Matrix
namespace StocBlock119
variable {m t : ℕ}

def useBlock (v : ℕ) (a : Subsets m t) (j : Fin (m*v)) :=
  decide ((finProdFinEquiv.symm j : Fin m × Fin v).1 ∈ a.val)

theorem marks (v : ℕ) (a : Subsets m t) :
    useBlock v a = mark (finProdFinEquiv ∘ pickCols v a.val) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [useBlock,mark,decide_eq_true_eq,Set.mem_range]
  constructor
  · intro h
    exact ⟨(⟨_,h⟩,(finProdFinEquiv.symm j : Fin m × Fin v).2),
      finProdFinEquiv.apply_symm_apply j⟩
  · rintro ⟨⟨i,u⟩,rfl⟩
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact i.property

variable (K : Type) [Field K] [Fintype K]
theorem start (m t v : ℕ) :
    let k := v*t + extra m t (Fintype.card K)
    potential (Q:=K) (H:=Fin k) (fun _ : Subsets m t => v*t)
      (fun _ => (⊥ : Space (Fin k) K)) (useBlock v) <
        Fintype.card (Fin k → K) ^ (m*v) := by
  intro k
  let d := extra m t (Fintype.card K)
  let N := Fintype.card (Fin k → K) ^ (m*v)
  have hp : 1 < Fintype.card K := Fintype.one_lt_card
  have b : m.choose t < Fintype.card K ^ d :=
    (Nat.le_pow_clog hp _).trans_lt (Nat.pow_lt_pow_right hp (Nat.lt_succ_self _))
  let w (a : Subsets m t) := future (Fintype.card K) (Fintype.card (Fin k))
    (Fintype.card (Fin k)) (miss (v*t)) (m*v) (useBlock v a)
    (Module.finrank K (⊥ : Space (Fin k) K))
  have h (a : Subsets m t) : Fintype.card K^d * w a ≤ N := by
    have e : Width (useBlock v a) = v*t := by
      rw [marks,width_mark (finProdFinEquiv.injective.comp (pick_inj _ _)),
        Fintype.card_prod,subset_size,Fintype.card_fin,mul_comm]
    exact fine K (Embedding.refl _) (v*t) d (useBlock v a)
      (.inl ⟨e.symm,by rw [e,Fintype.card_fin]⟩)
  change ∑ a,w a < N
  apply Nat.lt_of_mul_lt_mul_left (a:=Fintype.card K ^ d)
  rw [mul_sum]
  apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun a _ => h a))
  rw [sum_const,card_univ,subset_count,smul_eq_mul]
  exact Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos Fintype.card_pos)

variable {K} [DecidableEq K] (e : K ≃ Fin (Fintype.card K))

def columns (m t v : ℕ) :=
  let k := v*t + extra m t (Fintype.card K)
  assemble (fun _ : Subsets m t => Embedding.refl (Fin k))
    (fun _ => v*t) (family m t) 0 (vectors e k) (m*v) (useBlock v)

def selected (m t v : ℕ) :=
  let w := columns e m t v
  Matrix.of fun i (j : Fin m × Fin v) => w.cols (finProdFinEquiv j) i

theorem success (m t v : ℕ) (T : Finset (Fin m)) (hT : T.card = t) :
    ((selected e m t v).submatrix id (pickCols v T)).rank = Fintype.card (↥T × Fin v) := by
  let k := v*t + extra m t (Fintype.card K)
  let a : Subsets m t := ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩
  have h := matrix_correct (fun _ : Subsets m t => Embedding.refl (Fin k))
    (fun _ => v*t) (family m t) 0 (vectors e k) (family_complete m t)
    (fun c => List.mem_cons_of_mem _ (vectors_mem _ _ c)) (m*v) (useBlock v) (start K m t v) a
  rw [marks v a] at h
  rw [Fintype.card_prod,Fintype.card_coe,hT,Fintype.card_fin,mul_comm t v]
  have un := unmark (finProdFinEquiv.injective.comp (pick_inj v T)) (columns e m t v).cols
  refine un.trans ?_
  simp only [columns,assemble_eq]
  exact h
end StocBlock119
#print axioms StocBlock119.marks
#print axioms StocBlock119.start
#print axioms StocBlock119.success

open OAFallback119 OALevel119
namespace StocBlock119

def componentRows (m t v p : ℕ) [Fact p.Prime] : Finset (Fin m → Fin v → ZMod p) :=
  if h : p < m then
    let e := (ZMod.finEquiv p).symm.toEquiv.trans (finCongr (ZMod.card p).symm)
    words (selected e m t v)
  else
    let x := (Fin.castLEEmb (le_of_not_gt h)).trans (ZMod.finEquiv p).toEquiv.toEmbedding
    combine (fun _ : Fin v => ZMod p) (fun _ => univ.image (eval (t := t) x))

theorem component_ok (m t v p : ℕ) [Fact p.Prime] :
    Covers t (componentRows m t v p) ∧ (componentRows m t v p).card ≤ (p^v)^t * factor m t p := by
  unfold componentRows factor
  split
  next h =>
    let e := (ZMod.finEquiv p).symm.toEquiv.trans (finCongr (ZMod.card p).symm)
    obtain ⟨a,b⟩ := block_rows (selected e m t v) (success e m t v)
    refine ⟨a,?_⟩
    refine b.trans ?_
    rw [ZMod.card,pow_add,pow_mul]
  next h =>
    let x := (Fin.castLEEmb (le_of_not_gt h)).trans (ZMod.finEquiv p).toEquiv.toEmbedding
    refine ⟨combine_covers _ _ (fun _ => poly_rows x),?_⟩
    rw [combine_card,prod_const,card_univ,Fintype.card_fin,mul_one,← pow_mul,mul_comm,pow_mul]
    refine Nat.pow_le_pow_left (card_image_le.trans ?_) _
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]

def parts (m n t : ℕ) (p : Primes n) : Finset (Fin m → Digits n p) :=
  componentRows m t (n.factorization p.val) p.val

theorem parts_good (m n t : ℕ) : Good m n t (parts m n t) := by
  refine ⟨fun p => (component_ok _ _ _ _).1,fun p => ?_⟩
  rw [digit_card]
  exact (component_ok m t (n.factorization p.val) p.val).2

def build (m n t : ℕ) := combine (Digits n) (parts m n t)

theorem verified (m n t : ℕ) (hn : 2 ≤ n) (hm : t ≤ m) :
    let r := build m n t
    r.card = ∏ p, (parts m n t p).card ∧ n^t ≤ r.card ∧
      r.card ≤ StocSize119.fallback m n t ∧
      ∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → ∀ p,Digits n p,
        n^t * OAUniform119.count (OAUniform119.project T (fun x : ↥r => x.val)) a = r.card := by
  have g := parts_good m n t
  obtain ⟨h,e,l,u⟩ := arbitrary_rows m n t hn hm _ g.1 g.2
  refine ⟨e,l,u,?_⟩
  intro T ht a
  simpa only [alphabet hn] using h.multiplicity T ht a

end StocBlock119
#print axioms StocBlock119.component_ok
#print axioms StocBlock119.parts_good
#print axioms StocBlock119.verified

namespace StocBlock119
def actual (m n t : ℕ) := StocSize119.output m n t (build m n t).card

theorem bounded_program (K j : ℕ) :
    ∃ C D : ℕ, 1 ≤ C ∧ ∀ m n t : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n → m ≤ K*t →
      let w := (build m n t).card
      let N := actual m n t
      (∃ X : Fin w → Fin m → Fin n, OAAny119.Spec t X) ∧
      n^t ≤ w ∧ w ≤ StocSize119.fallback m n t ∧
      n^t ≤ N ∧ N^j ≤ (C*n)^((2*j+1)*t) ∧
      StocSize119.initial m n t ≤ N^D ∧ StocSize119.fallback m n t ≤ N^D := by
  obtain ⟨C,D,c,h⟩ := bounded K j
  exact ⟨C,D,c,fun m n t ht hm hn hr => h m n t ht hm hn hr _ (parts_good m n t)⟩

end StocBlock119
#print axioms StocBlock119.bounded_program
#check StocBlock119.verified
#check StocBlock119.bounded_program

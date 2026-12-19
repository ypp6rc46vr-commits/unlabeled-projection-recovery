import Check119.StocBlock
open Finset Function OALevel119 OAFallback119 OAUniform119 StocSize119
namespace StocBlock119

theorem additive_product {J : Type} [Fintype J] [DecidableEq J] (D : J → Type)
    [∀ j, AddCommGroup (D j)] [∀ j, DecidableEq (D j)]
    {m t : ℕ} (s : ∀ j, Finset (Fin m → D j)) (h : ∀ j,Covers t (s j)) :
    Covers t (combine D s) := by
  constructor
  · exact mem_image.mpr ⟨fun _ => 0,Fintype.mem_piFinset.mpr (fun j => (h j).zero),rfl⟩
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u+v,Fintype.mem_piFinset.mpr (fun j =>
      (h j).add _ (Fintype.mem_piFinset.mp hu j) _ (Fintype.mem_piFinset.mp hv j)),rfl⟩
  · intro T hT a
    choose x hx ha using fun j => (h j).onto T hT (fun i => a i j)
    exact ⟨_,mem_image.mpr ⟨x,Fintype.mem_piFinset.mpr hx,rfl⟩,fun i => funext fun j => ha j i⟩

abbrev Digits (n : ℕ) (p : Primes n) := Fin (n.factorization p.val) → ZMod p.val

theorem digit_card {n : ℕ} (p : Primes n) :
    Fintype.card (Digits n p) = p.val ^ n.factorization p.val := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem alphabet {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (∀ p,Digits n p) = n := by
  rw [Fintype.card_pi]
  simp_rw [digit_card]
  exact (prod_attach n.primeFactors (fun p => p ^ n.factorization p)).trans
    (Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0))

def factor (m t p : ℕ) := if p < m then p ^ extra m t p else 1

theorem factors (m n t : ℕ) :
    (∏ p : Primes n, factor m t p.val) =
    ∏ p ∈ smallPrimes m n, p ^ (Nat.clog p (m.choose t) + 1) := by
  rw [smallPrimes,prod_filter]
  exact prod_attach n.primeFactors (factor m t)

theorem prime_part (m n t : ℕ) (hm : t ≤ m) (p : Primes n) :
    ∃ s : Finset (Fin m → Digits n p), Covers t s ∧
      s.card ≤ Fintype.card (Digits n p)^t * factor m t p.val := by
  rw [digit_card,factor]
  split
  next small =>
    simpa only [ZMod.card] using small_component (ZMod p.val) m t (n.factorization p.val)
  next large =>
    obtain ⟨s,c,e⟩ := large_component (ZMod p.val) m t (n.factorization p.val) hm
      (by rw [ZMod.card]; omega)
    rw [ZMod.card] at e
    exact ⟨s,c,by rw [e,mul_one]⟩

theorem arbitrary_rows (m n t : ℕ) (hn : 2 ≤ n) (hm : t ≤ m)
    (s : ∀ p, Finset (Fin m → Digits n p)) (cv : ∀ p,Covers t (s p))
    (ub : ∀ p,(s p).card ≤ Fintype.card (Digits n p)^t * factor m t p.val) :
    Covers t (combine (Digits n) s) ∧
      (combine (Digits n) s).card = ∏ p, (s p).card ∧
      n^t ≤ (combine (Digits n) s).card ∧
      (combine (Digits n) s).card ≤ StocSize119.fallback m n t := by
  have h := additive_product (Digits n) s cv
  refine ⟨h,combine_card _ _,?_,?_⟩
  · simpa only [alphabet hn] using h.lower hm
  rw [combine_card]
  refine (prod_le_prod' (s := univ) fun p _ => ub p).trans ?_
  rw [prod_mul_distrib,prod_pow,← Fintype.card_pi,alphabet hn,factors]
  exact le_rfl

theorem product_rows (m n t : ℕ) (hn : 2 ≤ n) (hm : t ≤ m) :
    ∃ s : ∀ p, Finset (Fin m → Digits n p),
      (∀ p,Covers t (s p)) ∧
      (∀ p, (s p).card ≤ Fintype.card (Digits n p)^t * factor m t p.val) ∧
      Covers t (combine (Digits n) s) ∧
      (combine (Digits n) s).card = ∏ p, (s p).card ∧
      n^t ≤ (combine (Digits n) s).card ∧
      (combine (Digits n) s).card ≤ StocSize119.fallback m n t := by
  choose s cv ub using prime_part m n t hm
  exact ⟨s,cv,ub,arbitrary_rows m n t hn hm s cv ub⟩

theorem fallback_spec (m n t : ℕ) (hn : 2 ≤ n) (hm : t ≤ m) :
    ∃ w, n^t ≤ w ∧ w ≤ StocSize119.fallback m n t ∧
      ∃ X : Fin w → Fin m → Fin n, OAAny119.Spec t X := by
  obtain ⟨s,_,_,hc,_,lo,ub⟩ := product_rows m n t hn hm
  let A := combine (Digits n) s
  obtain ⟨r,h,_⟩ := OAAny119.change_labels (fun z : ↥A => z.val)
    (Fintype.card_coe _) (alphabet hn) Subtype.val_injective hc.multiplicity
  exact ⟨A.card,lo,ub,r,h⟩

end StocBlock119
#print axioms StocBlock119.additive_product
#print axioms StocBlock119.digit_card
#print axioms StocBlock119.alphabet
#print axioms StocBlock119.factors
#print axioms StocBlock119.prime_part
#print axioms StocBlock119.product_rows
#print axioms StocBlock119.fallback_spec
#print axioms StocBlock119.arbitrary_rows

namespace StocBlock119

def Good (m n t : ℕ) (s : ∀ p, Finset (Fin m → Digits n p)) :=
  (∀ p,Covers t (s p)) ∧
  ∀ p,(s p).card ≤ Fintype.card (Digits n p)^t * factor m t p.val

theorem attainable (m n t : ℕ) (hm : t ≤ m) : ∃ s, Good m n t s := by
  choose s cv ub using prime_part m n t hm
  exact ⟨s,cv,ub⟩

theorem bounded (K j : ℕ) :
    ∃ C D : ℕ, 1 ≤ C ∧ ∀ m n t : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n → m ≤ K*t →
      ∀ s, Good m n t s →
      let w := (combine (Digits n) s).card
      let N := StocSize119.output m n t w
      (∃ X : Fin w → Fin m → Fin n, OAAny119.Spec t X) ∧
      n^t ≤ w ∧ w ≤ StocSize119.fallback m n t ∧
      n^t ≤ N ∧ N^j ≤ (C*n)^((2*j+1)*t) ∧
      initial m n t ≤ N^D ∧ StocSize119.fallback m n t ≤ N^D := by
  obtain ⟨C,c,b⟩ := bounded_ratio K j
  obtain ⟨D,d⟩ := bounded_work K
  refine ⟨C,D,c,?_⟩
  intro m n t ht hm hn hr s hs w N
  obtain ⟨h,_,l,u⟩ := arbitrary_rows m n t hn hm s hs.1 hs.2
  obtain ⟨r,a,_⟩ := OAAny119.change_labels (fun z : ↥(combine (Digits n) s) => z.val)
    (Fintype.card_coe _) (alphabet hn) Subtype.val_injective h.multiplicity
  exact ⟨⟨r,a⟩,l,u,output_lower _ _ _ _ hn l,b m n t w ht hm hn hr l u,d m n t w ht hm hn hr l⟩

end StocBlock119
#print axioms StocBlock119.attainable
#print axioms StocBlock119.bounded

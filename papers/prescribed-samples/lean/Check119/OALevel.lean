import Mathlib.FieldTheory.Finite.GaloisField

namespace OALevel119
open Finset
abbrev Primes (n : ℕ) := ↥n.primeFactors

instance prime {n : ℕ} (i : Primes n) : Fact (Nat.Prime i.val) :=
  ⟨(Nat.mem_primeFactors.mp i.property).1⟩

abbrev fieldOf (n : ℕ) (i : Primes n) := GaloisField i.val (n.factorization i.val)

noncomputable instance finiteFieldOf (n : ℕ) (i : Primes n) : Fintype (fieldOf n i) :=
  Fintype.ofFinite _

theorem exponent {n : ℕ} (i : Primes n) : n.factorization i.val ≠ 0 :=
  Finsupp.mem_support_iff.mp i.property

theorem component {n : ℕ} (i : Primes n) :
    Fintype.card (fieldOf n i) = i.val ^ n.factorization i.val := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card _ _ (exponent i)

theorem product_card (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (∀ i, fieldOf n i) = n := by
  rw [Fintype.card_pi]
  simp_rw [component]
  exact (prod_attach n.primeFactors (fun p => p ^ n.factorization p)).trans
    (Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0))

theorem distinct (n : ℕ) : Function.Injective (fun i => Fintype.card (fieldOf n i)) := by
  intro i j e
  dsimp only at e
  rw [component,component] at e
  have h : i.val ∣ j.val := by
    have d : i.val ∣ j.val ^ n.factorization j.val := by
      rw [← e]
      exact dvd_pow_self _ (exponent i)
    exact (prime i).out.dvd_of_dvd_pow d
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (prime i).out (prime j).out).mp h)
end OALevel119

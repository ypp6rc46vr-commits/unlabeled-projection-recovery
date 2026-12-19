import Check119.OADistance
import Check119.OAUniform
open Finset
namespace OADistance119
variable {I : Type} [Fintype I] [DecidableEq I]
variable {M : I → Type} [∀ i, Fintype (M i)]

variable (P : ∀ i, M i → Prop) [∀ i, DecidablePred (P i)]

def hit (S : Finset I) (φ : ∀ i, M i) : ℕ :=
  ∏ i ∈ S, if P i (φ i) then 1 else 0

theorem hit_count (S : Finset I) :
    ∑ φ, hit P S φ =
      ∏ i, if i ∈ S then (univ.filter (P i)).card else Fintype.card (M i) := by
  let f := fun (i : I) (x : M i) => if i ∈ S then (if P i x then 1 else 0 : ℕ) else 1
  have ef (i : I) : ∑ x, f i x =
      if i ∈ S then (univ.filter (P i)).card else Fintype.card (M i) := by
    by_cases h : i ∈ S <;> simp [f,h]
  simp_rw [← ef]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro φ _
  simp [f,hit]

theorem hit_bound (S : Finset I) (n : ℕ)
    (h : ∀ i ∈ S, (univ.filter (P i)).card^4 * n^3 ≤ (Fintype.card (M i))^4) :
    (∑ φ, hit P S φ)^4 * n^(3*S.card) ≤ (Fintype.card (∀ i,M i))^4 := by
  have card : (∏ i, Fintype.card (M i)) = Fintype.card (∀ i,M i) := by
    simpa using Fintype.prod_sum (fun (i : I) (_ : M i) => (1:ℕ))
  have scale : n^(3*S.card) = ∏ i, if i ∈ S then n^3 else 1 := by
    simp [pow_mul]
  rw [hit_count,scale,← card,← prod_pow,← prod_pow,← prod_mul_distrib]
  apply prod_le_prod'
  intro i _
  by_cases hi : i ∈ S
  · simpa [hi] using h i hi
  · simp [hi]

def witnesses (J : Finset I) (φ : ∀ i,M i) : ℕ :=
  ∑ W ∈ J.powersetCard (Fintype.card I / 32), hit P (J \ W) φ

theorem witnesses_bound (J : Finset I) (n : ℕ) (hn : 2 ≤ n)
    (hJ : 29*Fintype.card I ≤ 32*J.card)
    (h : ∀ i ∈ J, (univ.filter (P i)).card^4 * n^3 ≤ (Fintype.card (M i))^4) :
    (∑ φ, witnesses P J φ)^32 * n^(14*Fintype.card I) ≤ (Fintype.card (∀ i,M i))^32 := by
  unfold witnesses
  rw [sum_comm]
  apply pair_bound _ _ _ _ _ hn
  · rw [card_powersetCard]
    exact Nat.choose_le_choose _ (card_le_univ J)
  intro W hw
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hw
  have le := hit_bound P (J \ W) n (fun i hi => h i (mem_sdiff.mp hi).1)
  have num : 21*Fintype.card I ≤ 3*(J \ W).card*8 := by
    rw [card_sdiff_of_subset sub,eq]
    omega
  have aux := Nat.pow_le_pow_left le 8
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at aux
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < n by omega) num)).trans aux

omit [∀ i, Fintype (M i)] in
theorem witnesses_positive (J : Finset I) (φ : ∀ i,M i)
    (hJ : 29*Fintype.card I ≤ 32*J.card)
    (h : (J.filter (fun i => ¬ P i (φ i))).card ≤ Fintype.card I/32) :
    1 ≤ witnesses P J φ := by
  obtain ⟨W,bad,sub,eq⟩ := exists_subsuperset_card_eq (filter_subset _ J) h (by omega)
  have e : hit P (J \ W) φ = 1 := by
    apply prod_eq_one
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact if_pos (by by_contra neg; exact b (bad (mem_filter.mpr ⟨a,neg⟩)))
  rw [← e]
  exact single_le_sum (f := fun W => hit P (J \ W) φ)
    (fun _ _ => Nat.zero_le _) (mem_powersetCard.mpr ⟨sub,eq⟩)

end OADistance119
#print axioms OADistance119.witnesses_bound
#print axioms OADistance119.witnesses_positive

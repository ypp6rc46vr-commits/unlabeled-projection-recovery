import Check119.OADistanceHistory
import Mathlib.Data.Rat.Lemmas

open Finset OASlots119
namespace OADistance119


theorem sum_den {A : Type} (S : Finset A) (f : A → ℚ) (d : ℕ)
    (h : ∀ x ∈ S, (f x).den ∣ d) : (∑ x ∈ S,f x).den ∣ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h a (mem_insert_self _ _))
      (ih (fun x hx => h x (mem_insert_of_mem hx))))

theorem prod_den {A : Type} (S : Finset A) (f : A → ℚ) (d : A → ℕ)
    (h : ∀ x ∈ S, (f x).den ∣ d x) : (∏ x ∈ S,f x).den ∣ ∏ x ∈ S,d x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (h a (mem_insert_self _ _))
      (ih (fun x hx => h x (mem_insert_of_mem hx))))

theorem ratio_den (x y : ℕ) : ((x:ℚ)/y).den ∣ y := by
  have h := Rat.den_dvd x y
  rw [Rat.divInt_eq_div] at h
  exact Int.natCast_dvd_natCast.mp (by simpa only [Int.cast_natCast] using h)

theorem probability_den {V D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] [AddCommGroup D]
    (L : V → D) (R : Finset V) (b : V → D) (hC : (compatible L R b).Nonempty)
    (x y : V) (hne : x ≠ y) (η : D) :
    (probability (compatible L R b) L x y η).den ∣ R.card.factorial := by
  have rem := history_remaining L R b
  have fixed (z : V) (hz : z ∉ R) : ∀ π ∈ compatible L R b, L (π z) = b z :=
    fun π hπ => (mem_filter.mp hπ).2 z hz
  by_cases hx : x ∈ R
  · by_cases hy : y ∈ R
    · have hr : 1 < R.card := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
      unfold probability
      rw [ratio (card_pos.mpr hC) (Nat.mul_pos (by omega) (by omega))
        (rem.count_pair hx hy hne η)]
      apply (ratio_den _ _).trans
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ R.card by omega)
      rw [hk,add_comm 2,Nat.factorial_succ,Nat.factorial_succ,show k+2-1=k+1 by omega,
        ← mul_assoc]
      exact dvd_mul_right _ _
    rw [rem.known_right hC hx (fixed y hy)]
    exact (ratio_den _ _).trans (Nat.dvd_factorial (card_pos.mpr ⟨x,hx⟩) le_rfl)
  by_cases hy : y ∈ R
  · rw [rem.known_left hC hy (fixed x hx)]
    exact (ratio_den _ _).trans (Nat.dvd_factorial (card_pos.mpr ⟨y,hy⟩) le_rfl)
  rw [known_both hC (fixed x hx) (fixed y hy)]
  split <;> simp

variable {I U Z Q D : Type} [Fintype I] [DecidableEq I]
  [Fintype U] [Fintype Z] [DecidableEq U] [Fintype Q] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]
  (code : U → I → Q) (b : I → Q) (mask : Z → I → D)

theorem conditional_den
    (L : ∀ i, {q // q ≠ b i} → D) (R : ∀ i, Finset {q // q ≠ b i})
    (a : ∀ i, {q // q ≠ b i} → D)
    (hne : ∀ i, (compatible (L i) (R i) (a i)).Nonempty) :
    (conditionalValue code b mask (fun i => extendLabel (b i) (L i))
      (fun i => compatible (L i) (R i) (a i))).den ∣ ∏ i,(R i).card.factorial := by
  apply sum_den
  intro p _
  rw [calcCoeffs_correct _ _ _ (nodup_toList _),toList_toFinset]
  simp only [small,Vector.getElem_ofFn,polynomial_sum]
  apply sum_den
  intro W _
  refine (prod_den _ _ (fun i => (R i).card.factorial) ?_).trans
    (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
  intro i hi
  obtain ⟨ha,hc,hxy⟩ := (mem_filter.mp (mem_sdiff.mp hi).1).2
  rw [chance_slots code b mask L _ p i ha hc]
  exact probability_den _ _ _ (hne i) _ _ (fun he => hxy (congrArg Subtype.val he)) _

omit [Fintype Q] [Fintype D] in
theorem cost_bound {M : I → Type} (label : ∀ i,M i → Q → D) (φ : ∀ i,M i) :
    cost code b mask label φ ≤ (Fintype.card (U × Z))^2 * 2^(Fintype.card I) := by
  have one (p : Pair U Z) (_ : p ∈ pairs U Z) :
      score code b mask label p φ ≤ 2^(Fintype.card I) := by
    let J := eligible code b p.1.1 p.2.1
    let hitW := fun W => hit (eqAt code mask label p) (J \ W) φ
    have h1 (W : Finset I) (_ : W ∈ J.powersetCard (Fintype.card I/32)) :
        hitW W ≤ 1 := by
      have e : ∏ _ ∈ J \ W,(1:ℕ) = 1 := by simp
      apply le_trans _ e.le
      apply prod_le_prod'
      intro i _
      split <;> decide
    have hh := sum_le_card_nsmul _ hitW 1 h1
    rw [smul_eq_mul,mul_one] at hh
    apply hh.trans
    rw [← card_univ,← card_powerset]
    exact card_le_card (fun W hW => mem_powerset.mpr (subset_univ _))
  have h := sum_le_card_nsmul _ _ _ one
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (by
    simpa only [Pair,Fintype.card_prod,pow_two] using card_le_univ (pairs U Z)))

end OADistance119
#print axioms OADistance119.probability_den
#print axioms OADistance119.conditional_den
#print axioms OADistance119.cost_bound

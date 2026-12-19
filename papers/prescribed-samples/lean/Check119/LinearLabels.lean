import Check119.LinearInteger
namespace LinearRepair119
open Finset
variable {m b Q t j k : ℕ}

/-- For any fixed prescription on J, choose the extra positions, their colors
and a copy number. A section below |J| has no copy numbers. -/
abbrev Extra (J : Finset (Fin m)) (b Q t k : ℕ) :=
  Σ S : ↥((Jᶜ : Finset (Fin m)).powersetCard (k-J.card)),
    (↥S.val → Fin b) × Fin (if J.card ≤ k then (weights m b Q t k).toNat else 0)

abbrev Extensions (J : Finset (Fin m)) (b Q t : ℕ) :=
  Σ k : Fin (m+1), Extra J b Q t k.val

theorem countExtra (s : Small m b Q t) (J : Finset (Fin m)) :
    (Fintype.card (Extra J b Q t k) : ℤ) = T m b J.card k * weights m b Q t k := by
  have hn : 0 ≤ weights m b Q t k := by
    by_cases h : k ≤ 4*t
    · exact (positive s h).le
    rw [truncate (by omega)]
  unfold Extra
  rw [Fintype.card_sigma]
  have u (S : ↥((Jᶜ : Finset (Fin m)).powersetCard (k-J.card))) :
      Fintype.card ↥S.val = k-J.card := by
    rw [Fintype.card_coe]
    exact (mem_powersetCard.mp S.property).2
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,u,sum_const,card_univ,
    Fintype.card_coe,card_powersetCard,Finset.card_compl,nsmul_eq_mul]
  by_cases e : J.card ≤ k
  · simp [T,e,Int.toNat_of_nonneg hn,mul_assoc]
  simp [T,e]

theorem countExtensions (s : Small m b Q t) (J : Finset (Fin m)) (hj : J.card ≤ t) :
    Fintype.card (Extensions J b Q t) = (Q+b)^(16*t-J.card) := by
  apply Int.ofNat_inj.mp
  unfold Extensions
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp_rw [countExtra s]
  rw [Fin.sum_univ_eq_sum_range (fun k => (T m b J.card k:ℤ) * weights m b Q t k)]
  simpa [moment,goal] using (lemmaSix s).1 _ hj

theorem countAll (s : Small m b Q t) :
    Fintype.card (Extensions (∅ : Finset (Fin m)) b Q t) = (Q+b)^(16*t) := by
  simpa using countExtensions s ∅ (by simp)
end LinearRepair119
#print axioms LinearRepair119.countExtra
#print axioms LinearRepair119.countExtensions
#print axioms LinearRepair119.countAll

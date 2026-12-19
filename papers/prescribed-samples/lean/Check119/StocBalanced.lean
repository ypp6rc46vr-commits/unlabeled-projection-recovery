import Check119.StocInput
open Finset StocInput119
namespace StocBalanced119
variable {n q : ℕ}

abbrev Slots (z : Fin n → ℕ) := (Fin n × Fin 4) ⊕ ((i : Fin n) × Fin (z i))

def plan (hn : 0 < n) (e : Equiv.Perm (Fin n)) (a : Fin n → Fin 4 → ℕ)
    (z : Fin n → ℕ) (ha : ∀ i j, n ≤ 4*a i j ∧ 4*a i j ≤ 3*n) :
    Channel (Slots z) n where
  a := Sum.elim (fun ij => e.symm ij.1) Sigma.fst
  b := Sum.elim Prod.fst Sigma.fst
  p := Sum.elim (fun ij => (a ij.1 ij.2:ℚ)/n) (fun _ => (a ⟨0,hn⟩ 0:ℚ)/n)
  bound := by
    have h (i j) : (1:ℚ)/4 ≤ (a i j:ℚ)/n ∧ (a i j:ℚ)/n ≤ 3/4 := by
      have p : (0:ℚ) < n := by exact_mod_cast hn
      have l : (n:ℚ) ≤ 4*(a i j:ℚ) := by exact_mod_cast (ha i j).1
      have u : 4*(a i j:ℚ) ≤ 3*(n:ℚ) := by exact_mod_cast (ha i j).2
      rw [le_div_iff₀ p,div_le_iff₀ p]
      constructor <;> linarith
    rintro (ij|_)
    · exact h ij.1 ij.2
    · exact h _ _
  den := by
    rintro (ij|_)
    · exact ⟨(a ij.1 ij.2:ℤ),by simp⟩
    · exact ⟨(a ⟨0,hn⟩ 0:ℤ),by simp⟩

variable (hn : 0 < n) (e : Equiv.Perm (Fin n)) (a : Fin n → Fin 4 → ℕ)
    (z : Fin n → ℕ) (ha : ∀ i j, n ≤ 4*a i j ∧ 4*a i j ≤ 3*n)
    (flow : ∀ i, n*z i + 4*n + (∑ j, a (e i) j) = q + (∑ j, a i j))

include hn ha flow in
theorem plan_mass (y : Fin n) :
    (n:ℚ) * ∑ x, weight (plan hn e a z ha) x y = q := by
  have pos : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have left (i : Fin n) (j : Fin 4) :
      (n:ℚ) * weight (plan hn e a z ha) (.inl (i,j)) y =
      (if i = e y then (a i j:ℚ) else 0) + (if i = y then (n:ℚ) - a i j else 0) := by
    simp only [weight,plan,hit,Sum.elim_inl,Equiv.symm_apply_eq]
    split_ifs <;> field_simp <;> ring
  have right (i : Fin n) (j : Fin (z i)) :
      (n:ℚ) * weight (plan hn e a z ha) (.inr ⟨i,j⟩) y = if i=y then (n:ℚ) else 0 := by
    simp only [weight,plan,hit,Sum.elim_inr]
    split <;> ring
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  simp only [mul_add,mul_sum,left,right,sum_add_distrib,sum_ite_irrel,sum_const_zero,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,
    if_true,Nat.cast_ofNat]
  have eq : (n:ℚ)*z y + 4*n + (∑ j, (a (e y) j:ℚ)) = q + (∑ j, (a y j:ℚ)) := by
    exact_mod_cast flow y
  linarith

include hn ha flow in
theorem slot_count : Fintype.card (Slots z) = q := by
  have t := sum_congr (s₁:=univ) rfl fun y _ => plan_mass hn e a z ha flow y
  rw [← mul_sum,sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have r (x : Slots z) : ∑ y, weight (plan hn e a z ha) x y = 1 := by
    simp [weight,hit,sum_add_distrib]
  simp only [r,sum_const,card_univ,nsmul_eq_mul,mul_one] at t
  exact_mod_cast (mul_left_cancel₀ (show (n:ℚ) ≠ 0 by exact_mod_cast hn.ne') t)

include hn ha flow in
theorem realize (Q : Type) [Fintype Q] (size : Fintype.card Q = q) :
    ∃ c : Channel Q n, Balanced c ∧ (univ.filter fun i => c.a i ≠ c.b i).card ≤ 4*n := by
  let b := plan hn e a z ha
  let f : Q ≃ Slots z := Fintype.equivOfCardEq (size.trans (slot_count hn e a z ha flow).symm)
  let c : Channel Q n := ⟨b.a ∘ f,b.b ∘ f,b.p ∘ f,fun i => b.bound (f i),fun i => b.den (f i)⟩
  refine ⟨c,fun y => ?_,?_⟩
  · have same : (∑ i,weight c i y) = ∑ x, weight b x y :=
      Fintype.sum_equiv f _ _ (fun _ => rfl)
    rw [same,size]
    exact plan_mass hn e a z ha flow y
  classical
  let E := (univ : Finset (Fin n × Fin 4)).image (fun p => (Sum.inl p : Slots z))
  rw [← card_image_of_injective _ f.injective]
  refine (card_le_card (t:=E) ?_).trans (card_image_le.trans ?_)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have ne : b.a (f i) ≠ b.b (f i) := (mem_filter.mp hi).2
    cases h : f i with
    | inl p => exact mem_image_of_mem _ (mem_univ p)
    | inr p => rw [h] at ne; exact (ne rfl).elim
  · simp [mul_comm]

end StocBalanced119
#print axioms StocBalanced119.plan_mass
#print axioms StocBalanced119.slot_count
#print axioms StocBalanced119.realize

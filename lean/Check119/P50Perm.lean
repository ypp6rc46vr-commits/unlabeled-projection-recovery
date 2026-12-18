import Check119.P50PermShared
namespace P50Perm
open Finset Equiv

variable {I : Type} [Fintype I] (σ : I → Row) {d : ℕ}

def rare := univ.filter (fun i => (fixed (σ i)).card = 1)

theorem rare_upper (edge : ∀ a b,(univ.filter fun i => σ i a = b).card ≤ d-1)
    (base : ∀ i, 3 ≤ cycles (σ i)) (meet : ∀ i j, ∃ x, σ i x = σ j x) :
    (rare σ).card ≤ d-1 := by
  have cap (a b : Label) (tag : ∀ k ∈ rare σ, σ k a=b) : (rare σ).card ≤ d-1 :=
    (card_le_card (t:=univ.filter (fun i => σ i a=b)) fun k hk =>
      mem_filter.mpr ⟨mem_univ _,tag k hk⟩).trans (edge a b)
  by_cases z : (rare σ).Nonempty
  · obtain ⟨i,hi⟩ := z
    have one (k) (hk : k ∈ rare σ) : (fixed (σ k)).card=1 := (mem_filter.mp hk).2
    have inv (k) (hk : k ∈ rare σ) := inv_of_one _ (base k) (one k hk)
    obtain ⟨c,pc,pu⟩ := fixed_single (one i hi)
    by_cases allc : ∀ k ∈ rare σ, σ k c=c
    · exact cap c c allc
    push Not at allc
    obtain ⟨j,hj,m⟩ := allc
    obtain ⟨b,qb,qu⟩ := fixed_single (one j hj)
    have ne : b ≠ c := fun h => m (h ▸ qb)
    obtain ⟨a,t,agreeAll⟩ := shared (inv i hi) (inv j hj) pc qb pu qu ne (meet i j)
    exact cap a t fun k hk => agreeAll _ (inv k hk) (fixed_single (one k hk)) (meet k i) (meet k j)
  rw [not_nonempty_iff_eq_empty.mp z,card_empty]
  omega

theorem rare_lower (edge : ∀ a b,(univ.filter fun i => σ i a = b).card ≤ d-1)
    (base : ∀ i, 3 ≤ cycles (σ i)) (i₀ : I) (ident : σ i₀ = 1) :
    2 * Fintype.card I + 3 ≤ 5*(d-1) + (rare σ).card := by
  classical
  have lb (i : I) : 2 + (if i=i₀ then 3 else 0) ≤
      (fixed (σ i)).card + if (fixed (σ i)).card=1 then 1 else 0 := by
    by_cases u : i=i₀
    · simp [u,ident,fixed,Label]
    have := fixed_lower _ (base i)
    rw [if_neg u]
    split <;> omega
  have b := sum_le_sum (s:=univ) fun i _ => lb i
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_ite_eq',if_pos (mem_univ _),sum_boole,
    card_univ,smul_eq_mul,Nat.cast_id,mul_comm] at b
  have upper : ∑ i, (fixed (σ i)).card ≤ 5 * (d-1) := by
    calc
      _ = ∑ i, ∑ x, if σ i x = x then 1 else 0 := by simp [fixed]
      _ = ∑ x, (univ.filter (fun i => σ i x=x)).card := by rw [sum_comm];simp
      _ ≤ ∑ _x : Label, (d-1) := sum_le_sum fun x _ => edge x x
      _ = _ := by simp [Label]
  exact b.trans (Nat.add_le_add_right upper _)

theorem bound (edge : ∀ a b,(univ.filter fun i => σ i a = b).card ≤ d-1)
    (pair : ∀ i j, 3 ≤ cycles ((σ i)⁻¹ * σ j)) (i₀ : I) :
    2 * Fintype.card I + 3 ≤ 6*(d-1) := by
  let p := fun i => (σ i₀)⁻¹ * σ i
  have cap (a b : Label) : (univ.filter fun i => p i a=b).card ≤ d-1 := by
    simpa only [p,Perm.mul_apply,Perm.inv_eq_iff_eq] using edge a (σ i₀ b)
  have base (i) : 3 ≤ cycles (p i) := pair i₀ i
  have meet (i j : I) : ∃ x, p i x=p j x := by
    obtain ⟨x,h⟩ := agree (pair i j)
    exact ⟨x,congrArg (fun a => (σ i₀)⁻¹ a) h⟩
  have a := rare_lower p cap base i₀ (inv_mul_cancel _)
  have b := rare_upper p cap base meet
  omega

theorem impossible (hd : 1 ≤ d) (edge : ∀ a b,(univ.filter fun i => σ i a = b).card ≤ d-1)
    (size : 3*d-2 ≤ Fintype.card I) (pair : ∀ i j, 3 ≤ cycles ((σ i)⁻¹ * σ j)) : False := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have := bound σ edge pair i
  omega

theorem six (edge : ∀ a b,(univ.filter fun i => σ i a = b).card ≤ 5)
    (size : 16 ≤ Fintype.card I) (pair : ∀ i j, 3 ≤ cycles ((σ i)⁻¹ * σ j)) : False :=
  impossible σ (d:=6) (by decide) edge size pair

theorem impossible_distinct (hd : 1 ≤ d) (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (size : 3*d-2 ≤ Fintype.card I) (pair : ∀ i j, i≠j → 3 ≤ cycles ((σ i)⁻¹ * σ j)) :
    False := by
  apply impossible σ hd edge size
  intro i j
  by_cases e : i=j
  · rw [e,inv_mul_cancel]
    simp [cycles,fixed,Label]
  exact pair i j e

theorem ten (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ 5)
    (size : 16 ≤ Fintype.card I) (i₀ : I) (base : ∀ i, 3 ≤ cycles ((σ i₀)⁻¹ * σ i)) :
    10 ≤ (rare fun i => (σ i₀)⁻¹ * σ i).card := by
  let p := fun i => (σ i₀)⁻¹ * σ i
  have cap (a b : Label) : (univ.filter fun i => p i a=b).card ≤ 6-1 := by
    simpa only [p,Perm.mul_apply,Perm.inv_eq_iff_eq] using edge a (σ i₀ b)
  have h := rare_lower p (d:=6) cap base i₀ (inv_mul_cancel _)
  change 10 ≤ (rare p).card
  omega

end P50Perm
#print axioms P50Perm.rare_upper
#print axioms P50Perm.rare_lower
#print axioms P50Perm.bound
#print axioms P50Perm.impossible
#print axioms P50Perm.six
#print axioms P50Perm.impossible_distinct
#print axioms P50Perm.ten

import Check119.OAFallbackComponent

open Finset Function OAUniform119
namespace OAFallback119

def cost (R : ℕ) : ℕ := (3*R+1)^((3*R+1)*R)

def weight (R t v : ℕ) : ℕ := if v ≤ 3*R then (3*R+1)^(R*t) else 1

theorem component (K : Type) [Field K] [Fintype K] [DecidableEq K] (m t R : ℕ)
    (ht : 1 ≤ t) (hr : m ≤ R*t) :
    ∃ s : Finset (Fin m → K), Covers t s ∧
      s.card ≤ weight R t (Fintype.card K) * (Fintype.card K)^(2*t) := by
  by_cases small : Fintype.card K ≤ 3*R
  · refine ⟨univ,all_rows,?_⟩
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,weight,if_pos small]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos Fintype.card_pos))
    exact (Nat.pow_le_pow_left (show Fintype.card K ≤ 3*R+1 by omega) m).trans
      (Nat.pow_le_pow_right (by omega) hr)
  obtain ⟨M,hM⟩ := large_matrix K m t R ht hr (lt_of_not_ge small)
  obtain ⟨hc,hs⟩ := matrix_rows K m t M hM
  exact ⟨_,hc,by simpa [weight,small] using hs⟩

variable {P : Type} [Fintype P]

theorem weight_prod (v : P → ℕ) (hinj : Injective v) (R t : ℕ) :
    ∏ p, weight R t (v p) ≤ (cost R)^t := by
  let S := univ.filter fun p => v p ≤ 3*R
  have le : S.card ≤ 3*R+1 := by
    rw [← card_image_of_injective S hinj,← card_range (3*R+1)]
    apply card_le_card
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  unfold weight cost
  rw [prod_ite,prod_const,prod_const_one,mul_one,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  rw [mul_comm (R*t),mul_assoc]
  exact Nat.mul_le_mul_right _ le

variable [DecidableEq P] (K : P → Type) [∀ p,Field (K p)] [∀ p,Fintype (K p)]
    [∀ p,DecidableEq (K p)]

def combine {m : ℕ} (s : ∀ p, Finset (Fin m → K p)) : Finset (Fin m → ∀ p,K p) :=
  (Fintype.piFinset s).image (fun x i p => x p i)

omit [∀ p,Field (K p)] [∀ p,Fintype (K p)] in
theorem combine_card {m : ℕ} (s : ∀ p, Finset (Fin m → K p)) :
    (combine K s).card = ∏ p, (s p).card := by
  have inj : Injective (fun (x : ∀ p, Fin m → K p) i p => x p i) := by
    intro x y h
    exact funext fun p => funext fun i => congrFun (congrFun h i) p
  rw [combine,card_image_of_injective _ inj,Fintype.card_piFinset]

omit [∀ p,Fintype (K p)] in
theorem combine_covers {m t : ℕ} (s : ∀ p, Finset (Fin m → K p))
    (h : ∀ p,Covers t (s p)) : Covers t (combine K s) := by
  constructor
  · exact mem_image.mpr ⟨fun _ => 0,Fintype.mem_piFinset.mpr (fun p => (h p).zero),rfl⟩
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u+v,Fintype.mem_piFinset.mpr (fun p =>
      (h p).add _ (Fintype.mem_piFinset.mp hu p) _ (Fintype.mem_piFinset.mp hv p)),rfl⟩
  · intro T hT a
    choose x hx ha using fun p => (h p).onto T hT (fun i => a i p)
    exact ⟨_,mem_image.mpr ⟨x,Fintype.mem_piFinset.mpr hx,rfl⟩,fun i => funext fun p => ha p i⟩

theorem fallback_two (hinj : Injective (fun p => Fintype.card (K p))) (m t R : ℕ)
    (ht : 1 ≤ t) (hm : t ≤ m) (hr : m ≤ R*t) :
    ∃ s : Finset (Fin m → ∀ p,K p), s.Nonempty ∧ Fintype.card (∀ p,K p)^t ≤ s.card ∧
      s.card ≤ (cost R * Fintype.card (∀ p,K p))^(2*t) ∧
      (∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → ∀ p,K p,
        Fintype.card (∀ p,K p)^t * count (project T (fun x : ↥s => x.val)) a = s.card) := by
  choose s hs hsize using fun p => component (K p) m t R ht hr
  have h := combine_covers K s hs
  refine ⟨_,⟨0,h.zero⟩,h.lower hm,?_,h.multiplicity⟩
  rw [combine_card,Fintype.card_pi,mul_pow]
  apply le_trans (prod_le_prod' (s := univ) (fun p _ => hsize p))
  rw [prod_mul_distrib,← prod_pow]
  apply Nat.mul_le_mul_right
  exact (weight_prod _ hinj R t).trans (Nat.pow_le_pow_right
      (show 0 < cost R from Nat.pow_pos (by omega)) (by omega))

theorem fallback (hinj : Injective (fun p => Fintype.card (K p))) (m t R : ℕ)
    (ht : 1 ≤ t) (hm : t ≤ m) (hr : m ≤ R*t) :
    ∃ s : Finset (Fin m → ∀ p,K p), s.Nonempty ∧ Fintype.card (∀ p,K p)^t ≤ s.card ∧
      s.card ≤ (cost R * Fintype.card (∀ p,K p))^(3*t) ∧
      (∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → ∀ p,K p,
        Fintype.card (∀ p,K p)^t * count (project T (fun x : ↥s => x.val)) a = s.card) := by
  obtain ⟨s,hs,hl,hu,h⟩ := fallback_two K hinj m t R ht hm hr
  have pos : 0 < cost R := Nat.pow_pos (by omega)
  exact ⟨s,hs,hl,hu.trans (Nat.pow_le_pow_right (Nat.mul_pos pos Fintype.card_pos) (by omega)),h⟩

end OAFallback119
#print axioms OAFallback119.component
#print axioms OAFallback119.weight_prod
#print axioms OAFallback119.combine_covers
#print axioms OAFallback119.combine_card
#print axioms OAFallback119.fallback_two
#print axioms OAFallback119.fallback

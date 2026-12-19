import Check119.OAFallback
namespace OAFallback119
open Finset Function Matrix OAUniform119

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m k t R : ℕ}

/-- Forbidden vectors for one step, including the spans of all subsets with t indices. -/
def forbidden (t : ℕ) (g : Fin m → Fin k → K) : Finset (Fin k → K) :=
  (powersetCard t (univ : Finset (Fin m))).biUnion fun T =>
    (univ : Finset (↥T → K)).image (fun c => ∑ i : ↥T, c i • g i)

theorem forbidden_card (t : ℕ) (g : Fin m → Fin k → K) :
    (forbidden t g).card ≤ m.choose t * Fintype.card K ^ t := by
  unfold forbidden
  apply card_biUnion_le.trans
  have hc : (powersetCard t (univ : Finset (Fin m))).card = m.choose t := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  rw [← Nat.nsmul_eq_mul,← hc]
  apply sum_le_card_nsmul
  intro T hT
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,(mem_powersetCard.mp hT).2]

theorem forbidden_mem (g : Fin m → Fin k → K) (hm : t ≤ m)
    {S : Finset (Fin m)} (hs : S.card ≤ t) {v : Fin k → K}
    (h : v ∈ Submodule.span K (g '' (S : Set (Fin m)))) : v ∈ forbidden t g := by
  obtain ⟨T,hST,hT,hc⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (show t ≤ (univ : Finset (Fin m)).card by simpa)
  have h' : v ∈ Submodule.span K (g '' (T : Set (Fin m))) :=
    Submodule.span_mono (Set.image_mono hST) h
  obtain ⟨c,e⟩ := (Fintype.mem_span_image_iff_exists_fun K).mp h'
  exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨hT,hc⟩,mem_image.mpr ⟨c,mem_univ _,e⟩⟩

/-- The default zero will not be reached under the bound proved below. -/
def firstFree (t : ℕ) (g : Fin m → Fin k → K) (L : List (Fin k → K)) : Fin k → K :=
  let bad := forbidden t g
  (L.find? (fun v => decide (v ∉ bad))).getD 0

theorem firstFree_spec (g : Fin m → Fin k → K) (L : List (Fin k → K)) (cover : ∀ v,v ∈ L)
    (lt : m.choose t * Fintype.card K ^ t < Fintype.card K ^ k) :
    firstFree t g L ∉ forbidden t g := by
  have lt' : (forbidden t g).card < (univ : Finset (Fin k → K)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    exact (forbidden_card t g).trans_lt lt
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card lt'
  unfold firstFree
  dsimp only
  cases e : L.find? (fun v => decide (v ∉ forbidden t g)) with
  | none => exact False.elim ((List.find?_eq_none.mp e v (cover v)) (decide_eq_true hv))
  | some a => simpa using List.find?_some e

/-- For every processed index set, every at most t+1 of its columns are independent. -/
def Good (t : ℕ) (g : Fin m → Fin k → K) (S : Finset (Fin m)) :=
  ∀ T : Finset (Fin m), T ⊆ S → T.card ≤ t+1 → LinearIndepOn K g (T : Set (Fin m))

theorem Good.step {g : Fin m → Fin k → K} {S : Finset (Fin m)} {i : Fin m}
    (good : Good t g S) (hm : t ≤ m) {v : Fin k → K} (free : v ∉ forbidden t g) :
    Good t (update g i v) (insert i S) := by
  intro T hT hsize
  have hs : T.erase i ⊆ S := by
    intro j hj
    exact (mem_insert.mp (hT (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
  have eq : Set.EqOn g (update g i v) (↑(T.erase i) : Set (Fin m)) := by
    intro j hj
    exact (update_of_ne (mem_erase.mp hj).1 v g).symm
  have ih := (good (T.erase i) hs ((card_erase_le).trans hsize)).congr eq
  by_cases hi : i ∈ T
  · have out : update g i v i ∉ Submodule.span K
        (update g i v '' (↑(T.erase i) : Set (Fin m))) := by
      rw [← eq.image_eq,update_self]
      intro h
      exact free (forbidden_mem g hm (by rw [card_erase_of_mem hi]; omega) h)
    simpa only [← coe_insert,insert_erase hi] using ih.insert out
  · simpa only [erase_eq_of_notMem hi] using ih

def greedy (t : ℕ) (L : List (Fin k → K)) : List (Fin m) → Fin m → Fin k → K
  | [] => 0
  | i :: rest =>
    let g := greedy t L rest
    update g i (firstFree t g L)

theorem greedy_good (L : List (Fin k → K)) (cover : ∀ v,v ∈ L)
    (hm : t ≤ m) (lt : m.choose t * Fintype.card K ^ t < Fintype.card K ^ k)
    (cols : List (Fin m)) : Good t (greedy t L cols) cols.toFinset := by
  induction cols with
  | nil =>
    intro T h _
    have e : T = ∅ := by simpa using h
    rw [e,coe_empty]
    exact linearIndepOn_empty _ _
  | cons i cols ih =>
    rw [greedy,List.toFinset_cons]
    exact ih.step hm (firstFree_spec _ L cover lt)

def greedyMatrix (m t : ℕ) (L : List (Fin k → K)) : Matrix (Fin k) (Fin m) K :=
  Matrix.of fun i j => greedy t L (List.finRange m) j i

theorem greedy_rank (L : List (Fin k → K)) (cover : ∀ v,v ∈ L) (hm : t ≤ m)
    (lt : m.choose t * Fintype.card K ^ t < Fintype.card K ^ k)
    (T : Finset (Fin m)) (hT : T.card ≤ t+1) :
    ((greedyMatrix m t L).submatrix id ((↑) : ↥T → Fin m)).rank = T.card := by
  have h := greedy_good L cover hm lt (List.finRange m) T
    (fun j _ => List.mem_toFinset.mpr (List.mem_finRange j)) hT
  rw [← Matrix.rank_transpose,← Fintype.card_coe]
  apply LinearIndependent.rank_matrix
  exact h

theorem large_greedy (L : List (Fin (2*t) → K)) (cover : ∀ v,v ∈ L)
    (ht : 1 ≤ t) (hm : t ≤ m) (hr : m ≤ R*t) (hv : 3*R < Fintype.card K) :
    Covers t (univ.image (encode (greedyMatrix m t L))) ∧
      (univ.image (encode (greedyMatrix m t L))).card ≤ Fintype.card K^(2*t) := by
  apply matrix_rows
  intro T hT
  apply greedy_rank L cover hm _ T (by omega)
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (choose_lt m t R _ ht hr hv) (Nat.pow_pos Fintype.card_pos)

/-- Counting candidates and coefficient tests for a single large component. -/
theorem enumeration_bound (L : List (Fin (2*t) → K)) (cover : ∀ v,v ∈ L) (nd : L.Nodup)
    (ht : 1 ≤ t) (hr : m ≤ R*t) (hv : 3*R < Fintype.card K)
    {n s : ℕ} (hn : Fintype.card K ≤ n) (hs : n^t ≤ s) :
    (∑ T ∈ powersetCard t (univ : Finset (Fin m)), Fintype.card (↥T → K)) < L.length ∧
    L.length ≤ s^2 := by
  have le : L.length = Fintype.card K ^ (2*t) := by
    have he : L.toFinset = univ := by ext v; simp [cover v]
    rw [← List.toFinset_card_of_nodup nd,he,card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [le]
  constructor
  · have hc (T : Finset (Fin m)) (hT : T ∈ powersetCard t univ) :
        Fintype.card (↥T → K) = Fintype.card K ^ t := by
      rw [Fintype.card_fun,Fintype.card_coe,(mem_powersetCard.mp hT).2]
    rw [sum_eq_card_nsmul hc,Nat.nsmul_eq_mul,card_powersetCard,card_univ,
      Fintype.card_fin,two_mul,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (choose_lt m t R _ ht hr hv) (Nat.pow_pos Fintype.card_pos)
  · rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hn t).trans hs) 2

section Assembly

def greedyRows (m t R : ℕ) (L : List (Fin (2*t) → K)) : Finset (Fin m → K) :=
  if Fintype.card K ≤ 3*R then univ else univ.image (encode (greedyMatrix m t L))

theorem greedyRows_spec (L : List (Fin (2*t) → K)) (cover : ∀ v,v ∈ L)
    (ht : 1 ≤ t) (hm : t ≤ m) (hr : m ≤ R*t) :
    Covers t (greedyRows m t R L) ∧
      (greedyRows m t R L).card ≤ weight R t (Fintype.card K) * Fintype.card K^(2*t) := by
  by_cases small : Fintype.card K ≤ 3*R
  · simp only [greedyRows,weight,small,if_true]
    refine ⟨all_rows,?_⟩
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos Fintype.card_pos))
    exact (Nat.pow_le_pow_left (show Fintype.card K ≤ 3*R+1 by omega) m).trans
      (Nat.pow_le_pow_right (by omega) hr)
  simpa [greedyRows,weight,small] using large_greedy L cover ht hm hr (lt_of_not_ge small)

variable {P : Type} [Fintype P] [DecidableEq P] (E : P → Type) [∀ p,Field (E p)]
    [∀ p,Fintype (E p)] [∀ p,DecidableEq (E p)]

def buildRows (m t R : ℕ) (L : ∀ p,List (Fin (2*t) → E p)) :=
  combine E (fun p => greedyRows m t R (L p))

theorem fallback_greedy (hinj : Injective (fun p => Fintype.card (E p))) (m t R : ℕ)
    (ht : 1 ≤ t) (hm : t ≤ m) (hr : m ≤ R*t)
    (L : ∀ p,List (Fin (2*t) → E p)) (cover : ∀ p v,v ∈ L p) :
    let s := buildRows E m t R L
    s.Nonempty ∧ Fintype.card (∀ p,E p)^t ≤ s.card ∧
      s.card ≤ (cost R * Fintype.card (∀ p,E p))^(2*t) ∧
      (∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → ∀ p,E p,
        Fintype.card (∀ p,E p)^t * count (project T (fun x : ↥s => x.val)) a = s.card) := by
  let s := fun p => greedyRows m t R (L p)
  have H (p : P) := greedyRows_spec (L p) (cover p) ht hm hr
  have h := combine_covers E s (fun p => (H p).1)
  refine ⟨⟨0,h.zero⟩,h.lower hm,?_,h.multiplicity⟩
  rw [buildRows,combine_card,Fintype.card_pi,mul_pow]
  apply le_trans (prod_le_prod' (s := univ) (fun p _ => (H p).2))
  rw [prod_mul_distrib,← prod_pow]
  apply Nat.mul_le_mul_right
  exact (weight_prod _ hinj R t).trans (Nat.pow_le_pow_right
      (show 0 < cost R from Nat.pow_pos (by omega)) (by omega))

end Assembly

end OAFallback119
#print axioms OAFallback119.forbidden_card
#print axioms OAFallback119.firstFree_spec
#print axioms OAFallback119.Good.step
#print axioms OAFallback119.greedy_rank
#print axioms OAFallback119.large_greedy
#print axioms OAFallback119.fallback_greedy
#print axioms OAFallback119.enumeration_bound

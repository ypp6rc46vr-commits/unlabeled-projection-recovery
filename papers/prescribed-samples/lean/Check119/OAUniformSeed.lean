import Check119.OAUniformRank

open Finset Function Matrix
namespace OAUniform119
variable {G P B R I : Type} [Fintype G] (K : P → Type) [∀ p, Field (K p)]
    (A : ∀ p, Matrix G (B ⊕ R) (K p))

def block (z : G → ∀ p, K p) (j : B ⊕ R) (p : P) : K p :=
  encode (A p) (fun g => z g p) j

def masks (period : I → B) (z : G → ∀ p, K p) (i : I) := block K A z (.inl (period i))
def replacements (z : G → ∀ p, K p) (r : R) := block K A z (.inr r)

def joint (T : Finset B) : ↥T ⊕ R → B ⊕ R := Sum.map Subtype.val id

theorem block_add (z z' : G → ∀ p, K p) (j : B ⊕ R) :
    block K A (z+z') j = block K A z j + block K A z' j := by
  funext p
  exact congrFun (encode_add (A p) (fun g => z g p) (fun g => z' g p)) j

/-- A componentwise preimage, for arbitrary prescribed values on the chosen mask
coordinates and the entire replacement block. -/
theorem block_surj [Fintype R] (T : Finset B)
    (h : ∀ p, ((A p).submatrix id (joint T)).rank = T.card + Fintype.card R)
    (w : ↥T ⊕ R → ∀ p, K p) :
    ∃ z : G → ∀ p, K p, ∀ j, block K A z (joint T j) = w j := by
  have ex (p) := encode_surj ((A p).submatrix id (joint T))
    (by rw [h,Fintype.card_sum,Fintype.card_coe]) (fun j => w j p)
  choose d hd using ex
  exact ⟨fun g p => d p g, fun j => funext (fun p => congrFun (hd p) j)⟩

variable [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] [∀ p, DecidableEq (K p)]

omit [DecidableEq P] in
theorem block_dist (t : ℕ) (hB : Fintype.card B = 128*t)
    (h : ∀ p (T : Finset B), T.card = 112*t →
      ((A p).submatrix id (fun i : ↥T => Sum.inl i.val)).rank = Fintype.card G)
    (z z' : G → ∀ p, K p) (hne : z ≠ z') :
    16*t < (univ.filter (fun j => block K A z (.inl j) ≠ block K A z' (.inl j))).card := by
  have ex : ∃ p, (fun g => z g p) ≠ (fun g => z' g p) := by
    by_contra! neg
    exact hne (funext (fun g => funext (fun p => congrFun (neg p) g)))
  obtain ⟨p,hp⟩ := ex
  let M := (A p).submatrix id (Sum.inl : B → B ⊕ R)
  have lt := agree_lt M (112*t) (h p) _ _ hp
  let S := univ.filter (fun i => encode M (fun g => z g p) i = encode M (fun g => z' g p) i)
  have sub : univ \ S ⊆ univ.filter (fun j => block K A z (.inl j) ≠ block K A z' (.inl j)) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_sdiff.mp hj).2
      (mem_filter.mpr ⟨mem_univ _,congrFun e p⟩)⟩
  refine lt_of_lt_of_le ?_ (card_le_card sub)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,hB]
  change S.card < 112*t at lt
  omega

variable [Fintype R] [DecidableEq R] [DecidableEq I] [DecidableEq G] [∀ p, Fintype (K p)]

/-- Distinct tested mask indices can be padded to t. No injectivity or periodicity
of the index map is required. A translation fixes all tested masks and induces
the desired translation on the replacement block. -/
theorem conditional_of_rank (period : I → B) (t : ℕ) (ht : t ≤ Fintype.card B)
    (h : ∀ p (T : Finset B), T.card = t →
      ((A p).submatrix id (joint T)).rank = t + Fintype.card R)
    (J : Finset I) (hJ : J.card = t) :
    Conditional J (masks K A period) (replacements K A) := by
  obtain ⟨T,sub,hT⟩ := exists_superset_card_eq
    (show (J.image period).card ≤ t from card_image_le.trans hJ.le) ht
  intro m a b
  let w : ↥T ⊕ R → ∀ p, K p := Sum.elim (fun _ => 0) (b-a)
  obtain ⟨d,hd⟩ := block_surj K A T (fun p => by rw [h p T hT,hT]) w
  apply card_equiv (Equiv.addRight d)
  intro z
  have hm : project J (masks K A period) (z+d) = project J (masks K A period) z := by
    funext j
    have e : block K A d (.inl (period j.val)) = 0 :=
      hd (.inl ⟨period j.val, sub (mem_image_of_mem period j.property)⟩)
    unfold project masks
    rw [block_add,e,add_zero]
  have hr : replacements K A (z+d) = replacements K A z + (b-a) := by
    funext r
    have e : block K A d (.inr r) = (b-a) r := hd (.inr r)
    unfold replacements
    rw [block_add,e]
    rfl
  simp only [mem_filter,mem_univ,true_and,Prod.mk.injEq,Equiv.coe_addRight,hm,hr]
  apply and_congr_right
  intro _
  constructor
  · intro e
    rw [e,add_sub_cancel]
  · intro e
    exact add_right_cancel (e.trans (add_sub_cancel a b).symm)

end OAUniform119
#print axioms OAUniform119.block_add
#print axioms OAUniform119.block_surj
#print axioms OAUniform119.block_dist
#print axioms OAUniform119.conditional_of_rank

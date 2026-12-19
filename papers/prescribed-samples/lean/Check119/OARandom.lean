import Check119.OAUniformRank
open Finset Matrix Function
namespace OARandom119

noncomputable section
open scoped Classical
variable {X Y : Type} [Fintype X]

def bad (P : X → Prop) := (univ.filter P).card

theorem fiber_card [AddCommGroup X] [Fintype Y] [AddCommGroup Y]
    (L : X → Y) (hs : Surjective L) (ha : ∀ x y, L (x+y) = L x + L y) :
    Fintype.card Y * bad (fun x => L x = 0) = Fintype.card X := by
  have h (y : Y) : (univ.filter (fun x => L x = y)).card = bad (fun x => L x = 0) := by
    obtain ⟨d,hd⟩ := hs y
    symm
    apply card_equiv (Equiv.addRight d)
    intro x
    simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,ha,hd,add_eq_right]
  have e := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := L)
    (fun _ _ => mem_univ _)
  rw [card_univ,sum_congr rfl (fun y _ => h y),sum_const,card_univ] at e
  exact e.symm

variable {H I E J Q : Type} [Field Q] [Fintype J]

theorem null_surj (α : E → H) (β : J → I) (ha : Injective α) (hb : Injective β)
    (v : J → Q) (hv : v ≠ 0) :
    Surjective (fun M : Matrix H I Q => (M.submatrix α β).mulVec v) := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! n
    exact hv (funext n)
  intro w
  refine ⟨Matrix.of (fun x y => if y = β j then extend α w 0 x / v j else 0),?_⟩
  funext e
  simp [mulVec,dotProduct,ha.extend_apply,hb.eq_iff,ite_mul,div_mul_cancel₀ _ hj]

variable [Fintype E] [Fintype H] [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq H]

theorem null_count (α : E → H) (β : J → I) (ha : Injective α) (hb : Injective β)
    (v : J → Q) (hv : v ≠ 0) :
    Fintype.card Q ^ Fintype.card E *
      bad (fun M : Matrix H I Q => (M.submatrix α β).mulVec v = 0) =
      Fintype.card (Matrix H I Q) := by
  have eq := fiber_card _ (null_surj α β ha hb v hv)
    (fun M N => Matrix.add_mulVec (M.submatrix α β) (N.submatrix α β) v)
  rw [Fintype.card_fun] at eq
  exact eq

theorem null_exists (A : Matrix E J Q) (h : A.rank ≠ Fintype.card J) :
    ∃ v, v ≠ 0 ∧ A.mulVec v = 0 := by
  by_contra! neg
  have ker : LinearMap.ker A.mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    exact Classical.byContradiction fun hn => neg v hn hv
  have e := A.mulVecLin.finrank_range_add_finrank_ker
  rw [ker,finrank_bot,add_zero,Module.finrank_pi] at e
  exact h e

end
end OARandom119
#print axioms OARandom119.fiber_card
#print axioms OARandom119.null_surj
#print axioms OARandom119.null_count
#print axioms OARandom119.null_exists

namespace OARandom119
open scoped Classical
variable {X Y : Type} [Fintype X]

theorem bad_union (s : Finset Y) (P : X → Prop) (A : Y → X → Prop) (d c : ℕ)
    (cover : ∀ x, P x → ∃ y ∈ s, A y x) (hc : ∀ y ∈ s, d * bad (A y) ≤ c) :
    d * bad P ≤ s.card * c := by
  let S y := univ.filter (A y)
  have sub : univ.filter P ⊆ s.biUnion S := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := cover x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,ey⟩⟩
  have h := Nat.mul_le_mul_left d ((card_le_card sub).trans card_biUnion_le)
  rw [mul_sum] at h
  exact h.trans (sum_le_card_nsmul s _ c hc)

theorem avoid_pair [Nonempty X] (P A : X → Prop) (d e a b : ℕ)
    (hp : d * bad P ≤ a * Fintype.card X) (ha : e * bad A ≤ b * Fintype.card X)
    (lt : a*e + b*d < d*e) : ∃ x, ¬ P x ∧ ¬ A x := by
  by_contra! neg
  have sub : (univ : Finset X) ⊆ univ.filter P ∪ univ.filter A := by
    intro x _
    by_cases h : P x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,neg x h⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at le
  apply (Nat.mul_lt_mul_of_pos_right lt (Fintype.card_pos (α := X))).not_ge
  calc
    _ ≤ d*e*(bad P + bad A) := Nat.mul_le_mul_left _ le
    _ = d * bad P * e + e * bad A * d := by rw [mul_add]; ac_rfl
    _ ≤ a * Fintype.card X * e + b * Fintype.card X * d :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ ha)
    _ = _ := by rw [add_mul]; ac_rfl

end OARandom119
#print axioms OARandom119.bad_union
#print axioms OARandom119.avoid_pair

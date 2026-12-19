import Check119.OARandomBound
import Check119.OADistanceBinomial
open Finset Matrix Function OAUniform119 OARandom119
namespace OAFallback119

theorem choose_lt (m t R v : ℕ) (ht : 1 ≤ t) (hr : m ≤ R*t) (hv : 3*R < v) :
    m.choose t < v ^ t := by
  apply Nat.lt_of_mul_lt_mul_right (a := t^t)
  apply lt_of_le_of_lt (OADistance119.choose_power m t)
  rw [← mul_pow]
  apply Nat.pow_lt_pow_left _ (by omega)
  exact (Nat.mul_le_mul_left 3 hr).trans_lt (by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hv ht)

theorem bad_all {X : Type} [Fintype X] (P : X → Prop) (h : ∀ x,P x) :
    bad P = Fintype.card X := by
  classical
  unfold bad
  rw [← card_univ]
  exact card_filter_eq_iff.mpr fun x _ => h x

variable (K : Type) [Field K] [Fintype K]

theorem large_matrix (m t R : ℕ) (ht : 1 ≤ t) (hr : m ≤ R*t) (hv : 3*R < Fintype.card K) :
    ∃ M : Matrix (Fin (2*t)) (Fin m) K, ∀ T : Finset (Fin m), T.card = t →
      (M.submatrix id ((↑) : ↥T → Fin m)).rank = T.card := by
  classical
  let X := Matrix (Fin (2*t)) (Fin m) K
  let P (M : X) (T : Finset (Fin m)) := (M.submatrix id ((↑) : ↥T → Fin m)).rank = T.card
  have fail (T : Finset (Fin m)) (hT : T.card = t) :
      Fintype.card K ^ t * bad (fun M : X => ¬P M T) ≤ Fintype.card X := by
    have H := bad_columns_gap K (id : Fin (2*t) → Fin (2*t)) ((↑) : ↥T → Fin m)
      injective_id Subtype.val_injective t (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
    rw [Fintype.card_coe] at H
    exact H
  have union := all_subsets_bad t (Fintype.card K ^ t) P fail
  rw [Fintype.card_fin] at union
  have bound := choose_lt m t R (Fintype.card K) ht hr hv
  by_contra! h
  have eq : bad (fun M => ∃ T : Finset (Fin m), T.card = t ∧ ¬P M T) = Fintype.card X :=
    bad_all _ h
  rw [eq] at union
  exact (Nat.mul_lt_mul_of_pos_right bound (Fintype.card_pos (α := X))).not_ge union

section
variable {D : Type} [AddCommGroup D] {m t : ℕ}

/-- A set of distinct rows closed under addition and realizing every t-projection. -/
structure Covers (t : ℕ) (s : Finset (Fin m → D)) : Prop where
  zero : (0 : Fin m → D) ∈ s
  add : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s
  onto : ∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → D, ∃ x ∈ s, ∀ i : ↥T, x i = a i

theorem Covers.uniform [DecidableEq D] {s : Finset (Fin m → D)} (h : Covers t s)
    (T : Finset (Fin m)) (hT : T.card = t) :
    UniformOn T (fun x : ↥s => x.val) := by
  let g := project T (fun x : ↥s => x.val)
  have le (a b : ↥T → D) : count g a ≤ count g b := by
    obtain ⟨v,hv,e⟩ := h.onto T hT (b-a)
    let f (x : ↥s) : ↥s := ⟨x.val + v,h.add _ x.property _ hv⟩
    have inj : Injective f := by
      intro x y eq
      exact Subtype.ext (add_right_cancel (congrArg Subtype.val eq))
    apply card_le_card_of_injOn f _ inj.injOn
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hxa : g x = a := (mem_filter.mp hx).2
    change g (f x) = b
    have ht' : g (f x) = g x + (b-a) := by
      funext i
      exact congrArg (x.val i + ·) (e i)
    rw [ht',hxa,add_sub_cancel]
  exact fun a b => le_antisymm (le a b) (le b a)

theorem Covers.multiplicity [Fintype D] [DecidableEq D] {s : Finset (Fin m → D)}
    (h : Covers t s) (T : Finset (Fin m)) (hT : T.card = t) (a : ↥T → D) :
    Fintype.card D ^ t * count (project T (fun x : ↥s => x.val)) a = s.card := by
  rw [← hT,projection_count T _ (h.uniform T hT),Fintype.card_coe]

theorem Covers.lower [Fintype D] [DecidableEq D] {s : Finset (Fin m → D)}
    (h : Covers t s) (hm : t ≤ m) : Fintype.card D ^ t ≤ s.card := by
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := t) (by simpa)
  have pos : 0 < count (project T (fun x : ↥s => x.val)) 0 :=
    card_pos.mpr ⟨⟨0,h.zero⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact (Nat.le_mul_of_pos_right _ pos).trans_eq (h.multiplicity T hT 0)

theorem all_rows [Fintype D] : Covers (D := D) (m := m) t univ := by
  refine ⟨mem_univ _,fun _ _ _ _ => mem_univ _,?_⟩
  intro T _ a
  exact ⟨(fun i => if h : i ∈ T then a ⟨i,h⟩ else 0),mem_univ _,fun i => by simp⟩
end

theorem matrix_rows [DecidableEq K] (m t : ℕ) (M : Matrix (Fin (2*t)) (Fin m) K)
    (h : ∀ T : Finset (Fin m), T.card = t → (M.submatrix id ((↑) : ↥T → Fin m)).rank = T.card) :
    Covers t (univ.image (encode M)) ∧ (univ.image (encode M)).card ≤ Fintype.card K^(2*t) := by
  refine ⟨⟨?_,?_,?_⟩,card_image_le.trans (by rw [card_univ,Fintype.card_fun,Fintype.card_fin])⟩
  · exact mem_image.mpr ⟨0,mem_univ _,by simp [encode]⟩
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u+v,mem_univ _,encode_add _ _ _⟩
  · intro T hT a
    obtain ⟨u,hu⟩ := encode_surj (M.submatrix id ((↑) : ↥T → Fin m))
      ((h T hT).trans (Fintype.card_coe _).symm) a
    exact ⟨encode M u,mem_image_of_mem _ (mem_univ u),fun i => congrFun hu i⟩

end OAFallback119
#print axioms OAFallback119.large_matrix
#print axioms OAFallback119.Covers.multiplicity
#print axioms OAFallback119.Covers.lower
#print axioms OAFallback119.matrix_rows

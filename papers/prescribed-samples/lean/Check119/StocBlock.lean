import Check119.StocSize
import Check119.OAAny
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Field.ZMod

open Finset Matrix Function OAFallback119 OAUniform119 OARandom119
namespace StocBlock119

def extra (m t p : ℕ) := Nat.clog p (m.choose t) + 1

def pickCols {m : ℕ} (v : ℕ) (T : Finset (Fin m)) (x : ↥T × Fin v) :=
  (x.1.val,x.2)

theorem pick_inj {m : ℕ} (v : ℕ) (T : Finset (Fin m)) : Injective (pickCols v T) := by
  intro a b h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) h2

section
variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem block_exists (m t v : ℕ) :
    let k := v*t + extra m t (Fintype.card K)
    ∃ M : Matrix (Fin k) (Fin m × Fin v) K, ∀ T : Finset (Fin m), T.card = t →
      (M.submatrix id (pickCols v T)).rank = Fintype.card (↥T × Fin v) := by
  classical
  intro k
  let d := extra m t (Fintype.card K)
  let X := Matrix (Fin k) (Fin m × Fin v) K
  let P (M : X) (T : Finset (Fin m)) := (M.submatrix id (pickCols v T)).rank =
    Fintype.card (↥T × Fin v)
  have small (T : Finset (Fin m)) (hT : T.card = t) :
      Fintype.card K ^ d * bad (fun M : X => ¬P M T) ≤ Fintype.card X := by
    apply bad_columns_gap K id (pickCols v T) injective_id (pick_inj v T)
    rw [Fintype.card_prod,Fintype.card_coe,hT,Fintype.card_fin,Fintype.card_fin,mul_comm t v]
  have u := all_subsets_bad t (Fintype.card K ^ d) P small
  rw [Fintype.card_fin] at u
  have hp : 1 < Fintype.card K := Fintype.one_lt_card
  have b : m.choose t < Fintype.card K ^ d :=
    (Nat.le_pow_clog hp _).trans_lt (Nat.pow_lt_pow_right hp (Nat.lt_succ_self _))
  by_contra! h
  have eq : bad (fun M => ∃ T : Finset (Fin m), T.card = t ∧ ¬P M T) = Fintype.card X :=
    bad_all _ h
  rw [eq] at u
  exact (Nat.mul_lt_mul_of_pos_right b (Fintype.card_pos (α := X))).not_ge u

variable {K}
def words {m v k : ℕ} (M : Matrix (Fin k) (Fin m × Fin v) K) :=
  univ.image (fun u : Fin k → K => fun i j => encode M u (i,j))

theorem block_rows {m t v k : ℕ} (M : Matrix (Fin k) (Fin m × Fin v) K)
    (h : ∀ T : Finset (Fin m), T.card = t →
      (M.submatrix id (pickCols v T)).rank = Fintype.card (↥T × Fin v)) :
    Covers t (words M) ∧ (words M).card ≤ Fintype.card K ^ k := by
  refine ⟨⟨?_,?_,?_⟩,card_image_le.trans (by rw [card_univ,Fintype.card_fun,Fintype.card_fin])⟩
  · exact mem_image.mpr ⟨0,mem_univ _,by funext i j; simp [encode]⟩
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u+v,mem_univ _,by funext i j; exact congrFun (encode_add M u v) (i,j)⟩
  · intro T hT a
    obtain ⟨u,hu⟩ := encode_surj (M.submatrix id (pickCols v T)) (h T hT)
      (fun x => a x.1 x.2)
    exact ⟨_,mem_image_of_mem _ (mem_univ u),fun i => funext fun j => congrFun hu (i,j)⟩

variable (K)
theorem small_component (m t v : ℕ) :
    ∃ s : Finset (Fin m → Fin v → K), Covers t s ∧
      s.card ≤ (Fintype.card K^v)^t * Fintype.card K ^ extra m t (Fintype.card K) := by
  obtain ⟨M,h⟩ := block_exists K m t v
  rw [← pow_mul,← pow_add]
  exact ⟨words M,block_rows M h⟩

end
end StocBlock119
#print axioms StocBlock119.pick_inj
#print axioms StocBlock119.block_exists
#print axioms StocBlock119.block_rows
#print axioms StocBlock119.small_component

namespace StocBlock119
variable {K : Type} [Field K] {m t : ℕ}

def eval (x : Fin m ↪ K) (w : Fin t → K) (i : Fin m) : K :=
  ∑ j, w j * (x i)^j.val

theorem interp [Fintype K] (x : Fin m ↪ K) (T : Finset (Fin m)) (hT : T.card = t) :
    Bijective (fun w : Fin t → K => fun i : ↥T => eval x w i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [hT]⟩
  intro w v h
  let u := T.orderIsoOfFin hT
  let f := fun i : Fin t => x (u i).val
  have inj : Injective f := fun _ _ e => u.injective (Subtype.ext (x.injective e))
  have z : (fun j => w j - v j) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro i
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h (u i))
  exact funext fun j => sub_eq_zero.mp (congrFun z j)

theorem poly_rows [Fintype K] [DecidableEq K] (x : Fin m ↪ K) :
    Covers t (univ.image (eval (t := t) x)) := by
  constructor
  · exact mem_image.mpr ⟨0,mem_univ _,by ext; simp [eval]⟩
  · intro a ha b hb
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨w+v,mem_univ _,by ext; simp [eval,add_mul,sum_add_distrib]⟩
  · intro T hT a
    obtain ⟨w,hw⟩ := (interp x T hT).surjective a
    exact ⟨_,mem_image_of_mem _ (mem_univ w),fun i => congrFun hw i⟩

variable (K) [Fintype K] [DecidableEq K]
theorem large_component (m t v : ℕ) (hm : t ≤ m) (le : m ≤ Fintype.card K) :
    ∃ s : Finset (Fin m → Fin v → K), Covers t s ∧ s.card = (Fintype.card K^v)^t := by
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card K by simpa)
  let s := univ.image (eval (t := t) x)
  have cv : Covers t s := poly_rows x
  have eq : s.card = Fintype.card K^t :=
    le_antisymm (card_image_le.trans (by rw [card_univ,Fintype.card_fun,Fintype.card_fin])) (cv.lower hm)
  let d := fun _ : Fin v => K
  refine ⟨combine d (fun _ => s),combine_covers d _ (fun _ => cv),?_⟩
  rw [combine_card]
  simp only [eq,prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm t v]

end StocBlock119
#print axioms StocBlock119.interp
#print axioms StocBlock119.poly_rows
#print axioms StocBlock119.large_component

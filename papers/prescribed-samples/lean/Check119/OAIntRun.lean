import Mathlib.Data.List.ProdSigma
import Check119.OAIntPick
import Check119.OAFastMapArray

namespace OAIntCoeff119
open OAFastMap119 OADistance119 OAUniform119 Finset

def work (w : ℕ) := w * (w * (w^2 * (w * (2+(w+1)*3)+1)+1))
def bits (w : ℕ) := 2*w+(1+w*w)*w+1

theorem work_bound {m s n q : ℕ} (hm : 0 < m) (hs : 0 < s) (hn : n ≤ s) (hq : q ≤ s) :
    m*q*(n*(quota m s+1)) ≤ work (m*s) ∧ width m s + 1 ≤ bits (m*s) := by
  have a : m ≤ m*s := Nat.le_mul_of_pos_right _ hs
  have b : s ≤ m*s := Nat.le_mul_of_pos_left _ hm
  have c := (Nat.div_le_self m 32).trans a
  have d := hn.trans b
  have e := Nat.mul_le_mul_left m hq
  constructor
  · unfold work quota
    exact Nat.mul_le_mul e (Nat.mul_le_mul d (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.pow_le_pow_left b _) (Nat.add_le_add_right (Nat.mul_le_mul a
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right c _)) _)) _)) _))
  · unfold width bits
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ b)
      (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul b b) _) a)) _

variable {I Q U Z D R : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D] [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (b : I → Q) (code : U → I → Q) (mask : Z → I → D)
  (iE : I ≃ Fin (Fintype.card I)) (qE : Q ≃ Fin (Fintype.card Q))
  (dE : D ≃ Fin (Fintype.card D)) (hd : Fintype.card D ∣ Fintype.card Q - 1)

def runMap : Eval (I → Q → D) :=
  let L : Base b D := fun i => OAFastSlot119.labels qE dE hd (b i)
  let y := loop b code mask (scan iE) (scan dE) (schedule b iE qE) (beginTable b L)
  ⟨read b y.val,y.ops,y.peak⟩

theorem scan_len {A : Type} [Fintype A] (e : A ≃ Fin (Fintype.card A)) :
    (scan e).length = Fintype.card A := by simp [scan]

theorem run_bound (hm : 0 < Fintype.card I)
    (hq : Fintype.card Q ≤ Fintype.card (U × Z))
    (hn : Fintype.card D ≤ Fintype.card (U × Z)) :
    let z := runMap b code mask iE qE dE hd
    let w := Fintype.card I * Fintype.card (U × Z)
    z.val = make b code mask iE qE dE hd ∧ z.ops ≤ work w ∧ z.peak.size ≤ bits w := by
  let L : Base b D := fun i => OAFastSlot119.labels qE dE hd (b i)
  obtain ⟨eq,a,c⟩ := loop_cost b code mask (scan iE) (scan dE) (scan_len iE).le hq
    (schedule b iE qE) (good_begin b L)
  have e : (schedule b iE qE).length ≤ Fintype.card I * Fintype.card Q := by
    unfold schedule
    refine (List.length_filterMap_le _ _).trans ?_
    exact le_of_eq ((List.length_product (scan iE) (scan qE)).trans (congrArg₂ (· * ·) (scan_len iE) (scan_len qE)))
  rw [scan_len] at a
  obtain ⟨wo,bi⟩ := work_bound hm (lt_of_lt_of_le Fintype.card_pos hn) hn hq
  refine ⟨congrArg (read b) eq, (a.trans (Nat.mul_le_mul_right _ e)).trans wo,?_⟩
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt c (Nat.pow_lt_pow_right (by decide) bi)

variable (F : Z → R → D) (slot : U → I → R)

theorem verified_map [Fintype R] [DecidableEq R] {t : ℕ}
    (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (hcode : ∀ J : Finset I, J.card = t → UniformOn J code)
    (hseed : ∀ J : Finset I, J.card = t → Conditional J mask F)
    (hslot : DistinctSlots code b slot)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (qs : Fintype.card Q ≤ Fintype.card (U × Z))
    (ns : Fintype.card D ≤ Fintype.card (U × Z))
    (cut : (Fintype.card (U × Z))^32 < (Fintype.card D)^(7*Fintype.card I)) :
    let z := runMap b code mask iE qE dE hd
    let w := Fintype.card I * Fintype.card (U × Z)
    ArraySpec t (Fintype.card (U × Z)) (OAUniform119.output code b mask F slot z.val) ∧
      z.ops ≤ work w ∧ z.peak.size ≤ bits w := by
  obtain ⟨e,a,c⟩ := run_bound b code mask iE qE dE hd (by omega) qs ns
  refine ⟨?_,a,c⟩
  dsimp only
  rw [e]
  exact make_array b code mask iE qE dE hd F slot ht hm hc hz hcode hseed hslot hq hn rfl cut

end OAIntCoeff119
#print axioms OAIntCoeff119.work_bound
#print axioms OAIntCoeff119.run_bound
#print axioms OAIntCoeff119.verified_map

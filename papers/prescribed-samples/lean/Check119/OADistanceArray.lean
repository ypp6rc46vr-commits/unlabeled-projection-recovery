import Check119.OADistanceMain
import Check119.OADistancePeriod
import Check119.OAUniformCount

open Finset OAUniform119
namespace OADistance119
variable {U Z A I Q D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- Exact support size, strength, distance and irredundancy of the array indexed by A. -/
structure ArraySpec [Fintype A] (t s : ℕ) (rows : A → I → D) : Prop where
  size : (univ.image rows).card = s
  simple : Function.Injective rows
  multiplicity : ∀ T : Finset I, T.card = t → ∀ a : ↥T → D,
    Fintype.card D ^ t * count (project T rows) a = s
  far : Far rows
  irredundant : ∀ C : Finset I, C.card ≤ t →
    Function.Injective (fun x : A => fun i : {i // i ∉ C} => rows x i)

variable [Fintype U] [DecidableEq U] [Fintype Z] [Fintype R] [DecidableEq R]
  [Fintype Q] [DecidableEq Q] [AddCommGroup D]
  (code : U → I → Q) (b : I → Q) (mask : Z → I → D) (F : Z → R → D)
  (slot : U → I → R)

theorem main_array {t s : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (hcode : ∀ J : Finset I, J.card = t → UniformOn J code)
    (hseed : ∀ J : Finset I, J.card = t → Conditional J mask F)
    (hslot : DistinctSlots code b slot)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (hd : Fintype.card D ∣ Fintype.card Q - 1)
    (hs : Fintype.card (U × Z) = s)
    (cut : s^32 < (Fintype.card D)^(7*Fintype.card I)) :
    ∃ φ : I → Q → D, Balanced b φ ∧
      ArraySpec t s (OAUniform119.output code b mask F slot φ) := by
  obtain ⟨φ,bal,far⟩ := exists_balanced_far code b mask F slot ht hm hc hz hq hn hd
    (by rw [hs]; exact cut)
  refine ⟨φ,bal,far.card.trans hs,far.injective,?_,far,fun C hC =>
    far.puncture C (by omega)⟩
  intro J hJ a
  rw [← hJ,exact_count J code b mask F slot φ (hcode J hJ) (hseed J hJ) hslot bal a,
    ← Fintype.card_prod,hs]

end OADistance119
#print axioms OADistance119.main_array

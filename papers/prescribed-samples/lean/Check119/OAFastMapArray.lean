import Check119.OAFastMapFar
import Check119.OADistanceArray

open OAFastSlot119 OASlots119 OADistance119 OAUniform119 Finset
namespace OAFastMap119
variable {I Q D U Z R : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D] [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (b : I → Q) (code : U → I → Q) (mask : Z → I → D)
  (iE : I ≃ Fin (Fintype.card I)) (qE : Q ≃ Fin (Fintype.card Q))
  (dE : D ≃ Fin (Fintype.card D)) (hd : Fintype.card D ∣ Fintype.card Q - 1)
  (F : Z → R → D) (slot : U → I → R)

def rows : U × Z → I → D :=
  let φ := make b code mask iE qE dE hd
  OAUniform119.output code b mask F slot φ

theorem make_array [Fintype R] [DecidableEq R] {t s : ℕ}
    (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (hcode : ∀ J : Finset I, J.card = t → UniformOn J code)
    (hseed : ∀ J : Finset I, J.card = t → Conditional J mask F)
    (hslot : DistinctSlots code b slot)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (hs : Fintype.card (U × Z) = s)
    (cut : s^32 < (Fintype.card D)^(7*Fintype.card I)) :
    ArraySpec t s (rows b code mask iE qE dE hd F slot) := by
  have far := make_far b code mask iE qE dE hd F slot ht hm hc hz hq hn (by rwa [hs])
  have bal := make_balanced b code mask iE qE dE hd
  refine ⟨far.card.trans hs,far.injective,?_,far,fun C hC => far.puncture C (by omega)⟩
  intro J hJ a
  have h := exact_count J code b mask F slot _ (hcode J hJ) (hseed J hJ) hslot bal a
  rw [hJ,← Fintype.card_prod,hs] at h
  exact h

end OAFastMap119
#print axioms OAFastMap119.make_array

import Check119.OADistanceMinimum
import Mathlib.Data.List.MinMax
open Finset OADistance119
namespace OAFastMap119

def scan {A : Type} [Fintype A] (e : A ≃ Fin (Fintype.card A)) : List A :=
  (List.finRange _).map e.symm

theorem scan_nodup {A : Type} [Fintype A] (e : A ≃ Fin (Fintype.card A)) :
    (scan e).Nodup := (List.nodup_finRange _).map e.symm.injective

theorem mem_scan {A : Type} [Fintype A] (e : A ≃ Fin (Fintype.card A)) (a : A) :
    a ∈ scan e := List.mem_map.mpr ⟨e a,List.mem_finRange _,e.symm_apply_apply _⟩

variable {I Q D : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  (b : I → Q) (iE : I ≃ Fin (Fintype.card I)) (qE : Q ≃ Fin (Fintype.card Q))

def asImage (a : I × Q) : Option (ImageIndex b) :=
  if h : a.2 ≠ b a.1 then some ⟨a,h⟩ else none

def schedule : List (ImageIndex b) :=
  ((scan iE).product (scan qE)).filterMap (asImage b)

omit [DecidableEq I] in
theorem schedule_nodup : (schedule b iE qE).Nodup := by
  apply List.Nodup.filterMap _ ((scan_nodup _).product (scan_nodup _))
  intro x y e h g
  have key (z : I × Q) (he : e ∈ asImage b z) : z = e.val := by
    unfold asImage at he
    split at he
    · exact congrArg Subtype.val (Option.some.inj he)
    · contradiction
  exact (key _ h).trans (key _ g).symm

omit [DecidableEq I] in
theorem mem_schedule (e : ImageIndex b) : e ∈ schedule b iE qE := by
  refine List.mem_filterMap.mpr ⟨e.val,List.mem_product.mpr ⟨mem_scan _ _,mem_scan _ _⟩,?_⟩
  rw [asImage,dif_pos e.property]

omit [Fintype I] in
theorem calc_ordered (k : ℕ) (cols : List I) (nd : cols.Nodup) (all : ∀ i,i ∈ cols)
    (J : Finset I) (p q : I → ℚ) (eq : ∀ i ∈ J, p i = q i) :
    calcCoeffs k p (cols.filter fun i => decide (i ∈ J)) =
      calcCoeffs k q J.toList := by
  have h : (cols.filter fun i => decide (i ∈ J)).toFinset = J := by
    ext i
    simp [all]
  rw [calcCoeffs_correct _ _ _ (nd.filter _),h,calcCoeffs_correct _ _ _ (nodup_toList _),
    toList_toFinset]
  congr 1
  exact prod_congr rfl (fun i hi => by rw [eq i hi])


def chooseLabel (labels : List D) (ok : D → Prop) [DecidablePred ok] (value : D → ℚ) :=
  List.argmin value (labels.filter fun d => decide (ok d))

theorem chooseLabel_spec (labels : List D) (all : ∀ d,d ∈ labels)
    (ok : D → Prop) [DecidablePred ok] (value : D → ℚ) (h : ∃ d, ok d) :
    ∃ d, chooseLabel labels ok value = some d ∧ ok d ∧ ∀ c, ok c → value d ≤ value c := by
  let L := labels.filter fun d => decide (ok d)
  have mem (d : D) : d ∈ L ↔ ok d := by simp [L,all]
  cases e : List.argmin value L with
  | none =>
    obtain ⟨d,hd⟩ := h
    have inL := (mem d).mpr hd
    rw [List.argmin_eq_none.mp e] at inL
    contradiction
  | some d =>
    have hmem : d ∈ List.argmin value L := e
    exact ⟨d,e,(mem d).mp (List.argmin_mem hmem),fun c hc =>
      List.le_of_mem_argmin ((mem c).mpr hc) hmem⟩

end OAFastMap119
#print axioms OAFastMap119.schedule_nodup
#print axioms OAFastMap119.mem_schedule
#print axioms OAFastMap119.calc_ordered
#print axioms OAFastMap119.chooseLabel_spec

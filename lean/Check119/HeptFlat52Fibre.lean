import Check119.HexFlat52Fibre
import Check119.HeptFlat52
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HeptFlat52
open Hept52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}

open HexFlat52 (Part Aligned glue cardinal)
variable {P Q : Type}

def massAt (a : Fin 7 → P) (f : Fin 7 → Q) (y : Q) (z : P) : ℕ :=
  ∑ i : Part a z, if f i.val=y then 1 else 0

theorem total (a : Fin 7 → P) (f : Fin 7 → Q) (y : Q) (s : Finset P) (h : ∀ i,a i∈s) :
    ∑ z ∈ s,massAt a f y z = ∑ i,if f i=y then 1 else 0 := by
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=s) (g:=a) (fun i _ => h i)
    (fun i => if f i=y then 1 else 0 : Fin 7 → ℕ)]
  apply sum_congr rfl
  intro z _
  exact (sum_subtype (p:=fun i => a i=z) (univ.filter (fun i => a i=z)) (fun i => by simp)
    (fun i => if f i=y then 1 else 0 : Fin 7 → ℕ)).symm

theorem extract (a b : Fin 7 → P) (f g : Fin 7 → Q) (z : P) (all : Aligned f g)
    (small : ∀ w : P, w≠z → Aligned (fun i : Part a w => f i.val) (fun i : Part b w => g i.val)) :
    Aligned (fun i : Part a z => f i.val) (fun i : Part b z => g i.val) := by
  apply cardinal
  intro y
  let s := insert z (univ.image a ∪ univ.image b)
  have eq : ∑ w ∈ s,massAt a f y w = ∑ w ∈ s,massAt b g y w := by
    rw [total a f y s (fun i => by simp [s,mem_image_of_mem _ (mem_univ i)]),
      total b g y s (fun i => by simp [s,mem_image_of_mem _ (mem_univ i)])]
    obtain ⟨e,m⟩ := all
    apply Fintype.sum_equiv e
    intro i
    rw [m]
  have part : ∑ w ∈ s.erase z,massAt a f y w = ∑ w ∈ s.erase z,massAt b g y w := by
    apply sum_congr rfl
    intro w hw
    obtain ⟨e,m⟩ := small w (mem_erase.mp hw).1
    unfold massAt
    apply Fintype.sum_equiv e
    intro i
    simp only [m i]
  rw [←sum_erase_add _ _ (show z∈s by simp [s]),←sum_erase_add s (massAt b g y)
    (show z∈s by simp [s]),part] at eq
  exact Nat.add_left_cancel eq

theorem tiny (a : Fin 7 → P) (z w : P) (large : 3 < Fintype.card (Part a z)) (ne : w≠z) :
    Fintype.card (Part a w) ≤ 3 := by
  rw [Fintype.card_subtype] at *
  have h : Disjoint (univ.filter fun i => a i=z) (univ.filter fun i => a i=w) :=
    disjoint_left.mpr fun _ p q => ne ((mem_filter.mp q).2.symm.trans (mem_filter.mp p).2)
  have t := card_le_univ ((univ.filter fun i => a i=z) ∪ (univ.filter fun i => a i=w))
  rw [card_union_of_disjoint h,Fintype.card_fin] at t
  omega

end
end HeptFlat52
#print axioms HeptFlat52.total
#print axioms HeptFlat52.extract
#print axioms HeptFlat52.tiny

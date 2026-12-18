import Check119.HexFlat52
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HexFlat52
open Hex52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}


variable {P Q U V : Type}

def Aligned (f : U → Q) (g : V → Q) := ∃ e : U ≃ V, ∀ i, f i=g (e i)
abbrev Part {U : Type} (f : U → P) (z : P) := {i // f i=z}

theorem glue (a : U → P) (b : V → P) (f : U → Q) (g : V → Q)
    (all : ∀ z : P, Aligned (fun i : Part a z => f i.val) (fun i : Part b z => g i.val)) :
    Aligned f g := by
  unfold Aligned at *
  choose e h using all
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv b)),fun i => ?_⟩
  exact h (a i) ⟨i,rfl⟩

theorem cardinal [Fintype U] [Fintype V] (f : U → Q) (g : V → Q)
    (same : ∀ y : Q,(∑ i, if f i=y then 1 else 0 : ℕ) = ∑ i, if g i=y then 1 else 0) :
    Aligned f g := by
  apply glue f g
  intro y
  have eq : Fintype.card (Part f y) = Fintype.card (Part g y) := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa using same y
  exact ⟨Fintype.equivOfCardEq eq,fun i => i.property.trans ((Fintype.equivOfCardEq eq) i).property.symm⟩

def massAt (a : Fin 6 → P) (f : Fin 6 → Q) (y : Q) (z : P) : ℕ :=
  ∑ i : Part a z, if f i.val=y then 1 else 0

theorem total (a : Fin 6 → P) (f : Fin 6 → Q) (y : Q) (s : Finset P) (h : ∀ i,a i∈s) :
    ∑ z ∈ s,massAt a f y z = ∑ i,if f i=y then 1 else 0 := by
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=s) (g:=a) (fun i _ => h i)
    (fun i => if f i=y then 1 else 0 : Fin 6 → ℕ)]
  apply sum_congr rfl
  intro z _
  exact (sum_subtype (p:=fun i => a i=z) (univ.filter (fun i => a i=z)) (fun i => by simp)
    (fun i => if f i=y then 1 else 0 : Fin 6 → ℕ)).symm

theorem extract (a b : Fin 6 → P) (f g : Fin 6 → Q) (z : P) (all : Aligned f g)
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

theorem tiny (a : Fin 6 → P) (z w : P) (large : 3 < Fintype.card (Part a z)) (ne : w≠z) :
    Fintype.card (Part a w) ≤ 3 := by
  rw [Fintype.card_subtype] at *
  have h : Disjoint (univ.filter fun i => a i=z) (univ.filter fun i => a i=w) :=
    disjoint_left.mpr fun _ p q => ne ((mem_filter.mp q).2.symm.trans (mem_filter.mp p).2)
  have t := card_le_univ ((univ.filter fun i => a i=z) ∪ (univ.filter fun i => a i=w))
  rw [card_union_of_disjoint h,Fintype.card_fin] at t
  omega

end
end HexFlat52
#print axioms HexFlat52.glue
#print axioms HexFlat52.cardinal
#print axioms HexFlat52.total
#print axioms HexFlat52.extract
#print axioms HexFlat52.tiny

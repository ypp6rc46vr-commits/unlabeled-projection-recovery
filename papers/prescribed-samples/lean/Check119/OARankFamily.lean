import Check119.OARankBudget
import Check119.OARandomExist

namespace OARankStep119
open Finset Function OAUniform119
open scoped Classical
noncomputable section

abbrev Subsets (m k : ℕ) := ↥(powersetCard k (univ : Finset (Fin m)))

theorem subset_count (m k : ℕ) : Fintype.card (Subsets m k) = m.choose k := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem subset_size {m k : ℕ} (T : Subsets m k) : Fintype.card ↥T.val = k :=
  (Fintype.card_coe _).trans (mem_powersetCard.mp T.property).2

def mark {m : ℕ} {J : Type} (β : J → Fin m) (i : Fin m) := decide (i ∈ Set.range β)

theorem width_mark {m : ℕ} {J : Type} [Fintype J] {β : J → Fin m} (h : Injective β) :
    Width (mark β) = Fintype.card J := by
  have e := Equiv.subtypeEquivRight (p := fun i => mark β i = true)
    (q := fun i => i ∈ Set.range β) (fun i => by simp [mark])
  exact (Fintype.card_congr e).trans (Fintype.card_congr (Equiv.ofInjective β h)).symm

abbrev Outer (m t : ℕ) := Subsets m t ⊕ Subsets m (8*t)
def height {m t : ℕ} : Outer m t → ℕ := Sum.elim (fun _ => 3*t) (fun _ => 4*t)
def outerRows {m t : ℕ} (j : Outer m t) : Fin (height j) ↪ Fin (4*t) :=
  Fin.castLEEmb (by
    cases j <;> simp [height]
    omega)
def outerCols {m t : ℕ} : Outer m t → Fin m → Bool :=
  Sum.elim (fun T => mark (fun i : ↥T.val => i.val)) (fun T => mark (fun i : ↥T.val => i.val))
def outerGoal {m t : ℕ} : Outer m t → ℕ := Sum.elim (fun _ => t) (fun _ => 4*t)

theorem choose_outer (Q : Type) [Field Q] [Fintype Q] (m t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hq : 16*m^2 < Fintype.card Q*t^2) :
    Success Q (outerRows (m:=m) (t:=t)) outerGoal outerCols := by
  refine outer_greedy Q _ _ _ t ht hm hq (subset_count _ _) (subset_count _ _) ?_ ?_
  · intro a
    exact ⟨rfl,Fintype.card_fin _,(width_mark (β:=fun i : ↥a.val => i.val)
      Subtype.val_injective).trans (subset_size a)⟩
  · intro b
    exact ⟨rfl,Fintype.card_fin _,(width_mark (β:=fun i : ↥b.val => i.val)
      Subtype.val_injective).trans (subset_size b)⟩

abbrev Seed (t : ℕ) := Subsets (128*t) t ⊕ Subsets (128*t) (112*t)
def small {t : ℕ} (a : Subsets (128*t) t) : (↥a.val ⊕ Fin (8*t)) → Fin (128*t+8*t) :=
  finSumFinEquiv ∘ joint a.val
def large {t : ℕ} (b : Subsets (128*t) (112*t)) (i : ↥b.val) : Fin (128*t+8*t) :=
  finSumFinEquiv (Sum.inl i.val)

def seedCols {t : ℕ} : Seed t → Fin (128*t+8*t) → Bool :=
  Sum.elim (fun a => mark (small a)) (fun b => mark (large b))
def seedGoal {t : ℕ} : Seed t → ℕ := Sum.elim (fun _ => 9*t) (fun _ => 18*t)

theorem choose_seed (Q : Type) [Field Q] [Fintype Q] (t : ℕ) (ht : 1 ≤ t)
    (hv : 2 ≤ Fintype.card Q) :
    Success Q (fun _ : Seed t => Function.Embedding.refl (Fin (18*t))) seedGoal seedCols := by
  refine seed_greedy Q _ _ _ t ht hv (subset_count _ _) (subset_count _ _) ?_ ?_
  · intro a
    refine ⟨rfl,Fintype.card_fin _,?_⟩
    change Width (mark (small a)) = 9*t
    rw [width_mark (β := small a) (finSumFinEquiv.injective.comp (OARandom119.joint_inj a.val)),
      Fintype.card_sum,subset_size a,Fintype.card_fin]
    omega
  · intro b
    refine ⟨rfl,Fintype.card_fin _,?_⟩
    change Width (mark (large b)) = 112*t
    exact (width_mark (β := large b) fun _ _ e => Subtype.ext (Sum.inl.inj
      (finSumFinEquiv.injective e))).trans (subset_size b)

end
end OARankStep119
#print axioms OARankStep119.subset_count
#print axioms OARankStep119.subset_size
#print axioms OARankStep119.width_mark
#print axioms OARankStep119.choose_outer
#print axioms OARankStep119.choose_seed

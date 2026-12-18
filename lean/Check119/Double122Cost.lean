import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

noncomputable section
namespace Double122
open Finset Equiv
open scoped Classical
variable {K T E : Type} [Fintype K] [Fintype T] [NormedAddCommGroup E]
def cost (X Y : K → E) (g : Perm K) := ∑ i, ‖X i - Y (g i)‖^2
def D (X Y : K → E) := univ.inf' univ_nonempty (cost X Y)
theorem opt (X Y : K → E) : ∃ g, D X Y = cost X Y g := by
  obtain ⟨g,hg,e⟩ := exists_min_image univ (cost X Y) univ_nonempty
  exact ⟨g,le_antisymm (inf'_le _ hg) (le_inf' _ _ e)⟩
theorem D_le (X Y : K → E) (g : Perm K) : D X Y ≤ cost X Y g := inf'_le (cost X Y) (mem_univ g)
theorem D_nonneg (X Y : K → E) : 0 ≤ D X Y :=
  le_inf' _ (cost X Y) (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
theorem D_self (X : K → E) : D X X = 0 :=
  le_antisymm ((D_le X X (Equiv.refl K)).trans (by simp [cost])) (D_nonneg _ _)
theorem D_symm (X Y : K → E) : D X Y = D Y X := by
  suffices h : ∀ X Y : K → E, D X Y ≤ D Y X from le_antisymm (h X Y) (h Y X)
  intro A B
  obtain ⟨g,hg⟩ := opt B A
  apply (D_le A B g.symm).trans_eq
  rw [hg,cost,← Equiv.sum_comp g (fun i => ‖A i - B (g.symm i)‖^2)]
  simp [cost,norm_sub_rev]

theorem D_index (X Y : K → E) (e : T ≃ K) : D (X ∘ e) (Y ∘ e) = D X Y := by
  apply le_antisymm
  · obtain ⟨g,hg⟩ := opt X Y
    apply (D_le _ _ (e.trans (g.trans e.symm))).trans_eq
    rw [hg]
    simpa [cost] using Equiv.sum_comp e (fun i => ‖X i - Y (g i)‖^2)
  · obtain ⟨g,hg⟩ := opt (X ∘ e) (Y ∘ e)
    apply (D_le _ _ (e.symm.trans (g.trans e))).trans_eq
    rw [hg]
    simpa [cost] using (Equiv.sum_comp e (fun i => ‖X i - Y (e (g (e.symm i)))‖^2)).symm

def join (X : K → E) (U : T → E) (z : E) : K ⊕ T → E := Sum.elim X (fun i => U i + z)
theorem joined (X Y : K → E) (U V : T → E) (z : E) (p : Perm K) (q : Perm T) :
    cost (join X U z) (join Y V z) (sumCongr p q) = cost X Y p + cost U V q := by
  simp [cost,Fintype.sum_sum_type,join]

theorem D_join (X Y : K → E) (U V : T → E) (z : E) :
    D (join X U z) (join Y V z) ≤ D X Y + D U V := by
  obtain ⟨p,hp⟩ := opt X Y
  obtain ⟨q,hq⟩ := opt U V
  rw [hp,hq,← joined X Y U V z]
  exact D_le .. 

theorem blocks (g : Perm (K ⊕ T))
    (h : ∀ a b, g (.inl a) ≠ .inr b ∧ g (.inr b) ≠ .inl a) :
    ∃ (p : Perm K) (q : Perm T), g = sumCongr p q := by
  have hin (a : K) : ∃ c, g (.inl a) = .inl c := by
    cases e : g (.inl a) with
    | inl c => exact ⟨c,rfl⟩
    | inr b => exact False.elim ((h a b).1 e)
  have hout (b : T) : ∃ c, g (.inr b) = .inr c := by
    cases e : g (.inr b) with
    | inr c => exact ⟨c,rfl⟩
    | inl a => exact False.elim ((h a b).2 e)
  choose p hp using hin
  choose q hq using hout
  have ip : Function.Injective p := fun a b e => Sum.inl.inj (g.injective
    ((hp a).trans ((congrArg Sum.inl e).trans (hp b).symm)))
  have iq : Function.Injective q := fun a b e => Sum.inr.inj (g.injective
    ((hq a).trans ((congrArg Sum.inr e).trans (hq b).symm)))
  refine ⟨ofBijective p (Finite.injective_iff_bijective.mp ip),
    ofBijective q (Finite.injective_iff_bijective.mp iq),?_⟩
  ext i
  cases i with
  | inl a => exact hp a
  | inr b => exact hq b
end Double122
#print axioms Double122.D_symm
#print axioms Double122.D_index
#print axioms Double122.D_join
#print axioms Double122.blocks

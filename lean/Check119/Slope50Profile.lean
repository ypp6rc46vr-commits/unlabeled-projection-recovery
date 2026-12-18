import Check119.Slope50Graph
import Check119.Pow50
noncomputable section
namespace Slope50
open Module Submodule P50 Flag50
open scoped Classical
def width (n : ℕ) := 2*(n-1)
structure Profile (n s : ℕ) where
  le : s+1 ≤ n
  X : Side s (width n)
  Y : Side s (width n)
  cx : ∑ i,X i = 0
  cy : ∑ i,Y i = 0
  off : ∀ i j,X i ≠ Y j

variable {n s r d : ℕ}
def spaces (P : Profile n s) (g : Perm s) := line P.X P.Y g
def Valid (P : Profile n s) (w : Perm s → ℝ) := (∀ g,0 ≤ w g) ∧
  ∀ H : sub (width n), (∑ g,w g*finrank ℝ (spaces P g ⊓ H : sub (width n))) ≤ finrank ℝ H
def scores (n : ℕ) : Set ℝ := {z | ∃ s,∃ P : Profile n s, ∃ w,Valid P w ∧ z = ∑ g,w g}

theorem span_fixed (b : D) (S : Set (Vec r))
    (h : ∀ y ∈ S,delta b y = 0) (x : Vec r) (hx : x ∈ span ℝ S) :
    delta b x ∈ span ℝ S := by
  induction hx using Submodule.span_induction with
  | mem y hy => rw [h y hy];exact zero_mem _
  | zero => rw [show delta b (0 : Vec r) = 0 by ext;simp [delta]];exact zero_mem _
  | add y z _ _ hy hz =>
    rw [show delta b (y+z) = delta b y + delta b z by ext;simp [delta]]
    exact add_mem hy hz
  | smul c y hy ih =>
    rw [show delta b (c • y) = c • delta b y + b c • y by
      ext i;simp [delta,Derivation.leibniz,mul_comm]]
    exact add_mem (smul_mem _ c ih) (smul_mem _ _ hy)
theorem reduce_size {I : Type} {m : ℕ} {v : I × Fin d → ℝ} (le : m ≤ n) : Recover n v → Recover m v := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun ok => ih (Pow50.step ok)


open MeasureTheory
theorem fail {I : Type} [Fintype I] (P : Profile n s) (σ : I → Perm s) (hd : 2*width n ≤ d)
    (pack : ∀ H : sub (width n),(∑ i,finrank ℝ (spaces P (σ i) ⊓ H : sub (width n))) ≤
      (d-2*width n)*finrank ℝ H) :
    ∀ᵐ v : I × Fin d → ℝ ∂volume, ¬ Recover n v := by
  let a := d-width n
  have de : d = width n+a := by omega
  suffices h : ∀ᵐ v : I × Fin (width n+a) → ℝ ∂volume, ¬ Recover n v by rw [←de] at h;exact h
  let c := fun z : I × Fin (s+1) × Fin (width n) => diff P.X P.Y (σ z.1) z.2.1 z.2.2
  have fixed (b : freeze c) (i : I) (x) (hx : x ∈ spaces P (σ i)) :
      delta b.val x ∈ spaces P (σ i) := by
    apply span_fixed b.val _ _ _ hx
    rintro _ ⟨j,rfl⟩
    exact funext fun k => congrFun (show M122Jac.effects c b.val = 0 from b.property) (i,j,k)
  have cnt : d-2*width n = a-width n := by omega
  rw [cnt] at pack
  apply (ae_free c _).mono
  intro v hv ok
  obtain ⟨g,inj,h⟩ := graph (a:=a) v c (fun i => spaces P (σ i)) (by omega) pack hv fixed
  have red := reduce_size P.le ok
  have same := red (g ∘ P.X) (g ∘ P.Y) (fun i => by
    refine ⟨σ i,fun j => ?_⟩
    have eq := h i _ (subset_span (Set.mem_range_self (f:=diff P.X P.Y (σ i)) j))
    unfold diff at eq
    rw [map_sub,dotProduct_sub] at eq
    exact sub_eq_zero.mp eq)
  obtain ⟨p,hp⟩ := same
  exact P.off 0 (p 0) (inj (hp 0))
end Slope50
#print axioms Slope50.span_fixed
#print axioms Slope50.fail

import Check119.Small51Price
import Check119.M122PreCount
import Check119.Iso51
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 1200000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}


abbrev D := Derivation ℤ ℝ ℝ
abbrev DualD := Module.Dual ℝ D

def delta (d : D) (x : Dom) : Dom := (fun i => d (x.1 i),fun i => d (x.2 i))
def jet (x y : Dom) : DualD where
  toFun d := form (delta d x) y
  map_add' a b := by
    rw [show delta (a+b) x = delta a x + delta b x from rfl,form_add_left]
  map_smul' c a := by
    rw [show delta (c • a) x = c • delta a x from rfl,form_smul_left];rfl

theorem jet_add (x y z : Dom) : jet x (y+z) = jet x y + jet x z :=
  LinearMap.ext (fun _ => form_add_right _ _ _)
theorem jet_smul (x y : Dom) (c : ℝ) : jet x (c • y) = c • jet x y :=
  LinearMap.ext (fun _ => form_smul_right _ _ _)

theorem skew (iso : O ≤ perp O) {x y : Dom} (hx : x ∈ O) (hy : y ∈ O) :
    jet x y = -jet y x := by
  apply LinearMap.ext
  intro d
  change form (delta d x) y = -form (delta d y) x
  rw [eq_neg_iff_add_eq_zero]
  have h := congrArg d (show form x y = 0 from iso hx _ hy)
  simp only [form,map_sub,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,map_zero] at h
  simp only [form,delta]
  simp only [mul_comm] at h ⊢
  linarith only [h]

theorem jet_self (iso : O ≤ perp O) {x : Dom} (hx : x ∈ O) : jet x x = 0 := by
  apply LinearMap.ext
  intro d
  have h : jet x x d = -jet x x d := DFunLike.congr_fun (skew iso hx hx) d
  rw [LinearMap.zero_apply]
  linarith

theorem flat {g : P50.Perm 4} {x y : Dom} (hx : x ∈ L g) (hy : y ∈ L g) : jet x y = 0 := by
  apply LinearMap.ext
  intro d
  have t : delta d x ∈ L g := (graph _ _).mpr (fun i => congrArg d ((graph _ _).mp hx i))
  exact (show L g ≤ perp (L g) from (perp_L g).ge) t _ hy

theorem jet_base (iso : O ≤ perp O) (bo : base ≤ O) {x y : Dom}
    (hx : x ∈ base) (hy : y ∈ O) : jet x y = 0 := by
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
  have b : F51.diag ∈ O := bo (subset_span (Set.mem_singleton _))
  have z : jet F51.diag y = 0 := by
    ext d
    change form (delta d F51.diag) y = 0
    rw [show delta d F51.diag = 0 by ext <;> simp [delta,F51.diag,d.map_one_eq_zero],form_zero_left]
  rw [skew iso (O.smul_mem c b) hy,jet_smul,skew iso hy b,z,neg_zero,smul_zero,neg_zero]

def Budget (O : F51.Sub) (n : ℕ) : Prop :=
  ∃ S : Submodule ℝ DualD, FiniteDimensional ℝ S ∧ finrank ℝ S ≤ n ∧
    ∀ x ∈ O,∀ y ∈ O,jet x y ∈ S

theorem free {g : P50.Perm 4} (le : A ≤ L g) : Budget A 0 :=
  ⟨⊥,inferInstance,by simp,fun _ a _ b => flat (le a) (le b)⟩

end
end Spin51
#print axioms Spin51.jet_add
#print axioms Spin51.jet_smul
#print axioms Spin51.skew
#print axioms Spin51.jet_self
#print axioms Spin51.flat
#print axioms Spin51.jet_base
#print axioms Spin51.free

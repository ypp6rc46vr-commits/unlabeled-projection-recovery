import Check119.Slope50Equivalent
import Check119.Slope50Power
noncomputable section
namespace Slope50
open Flag50
variable {n d : ℕ} {u : ℝ}

/-- The full-measure threshold. The lower estimate concerns typical tables only. -/
theorem threshold (hn : 2 ≤ n) (hu : IsGreatest (scores n) u) (hd : 2 ≤ d) :
    ∃ m : ℕ, IsLeast {j | Typical n d j} m ∧
      ((d:ℝ)-2*width n)*u-n.factorial < m ∧ m ≤ ⌊(d+C n)*u⌋₊+1 ∧
      |m-d*u| ≤ (2*width n+C n)*u+n.factorial+1 := by
  classical
  have h := (alpha_bounds hn hu).1
  have up := typical_upper (fun _ hx => hu.2 hx) (by linarith) hd
  have ex : ∃ m,Typical n d m := ⟨_,up⟩
  let m := Nat.find ex
  have hm : Typical n d m := Nat.find_spec ex
  have lo := typical_lower hu.1 hm
  have hi : m ≤ ⌊(d+C n)*u⌋₊+1 := Nat.find_min' ex up
  refine ⟨m,⟨hm,fun _ hj => Nat.find_min' ex hj⟩,lo,hi,?_⟩
  have pos : 0 ≤ u := by linarith
  have r := Nat.floor_le (mul_nonneg (add_nonneg (Nat.cast_nonneg d) (cpos n)) pos)
  have f : (m:ℝ) ≤ (⌊(d+C n)*u⌋₊:ℝ)+1 := by exact_mod_cast hi
  have c := mul_nonneg (cpos n) pos
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (width n)) pos
  have z := Nat.cast_nonneg (α:=ℝ) n.factorial
  rw [abs_le]
  constructor <;> linarith

theorem slope (n : ℕ) (hn : 2 ≤ n) :
    ∃ q : ℚ, IsGreatest (original n) (q:ℝ) ∧
      (Nat.log 2 (2*n):ℝ) ≤ q ∧ (q:ℝ) ≤ L n ∧
      ((q:ℝ) = L n ↔ ∃ k : ℕ,n = 2^k) ∧
      ∀ d : ℕ,2 ≤ d → ∃ m : ℕ,IsLeast {j | Typical n d j} m ∧
        ((d:ℝ)-2*width n)*q-n.factorial < m ∧ m ≤ ⌊(d+C n)*q⌋₊+1 ∧
        |m-d*(q:ℝ)| ≤ (2*width n+C n)*q+n.factorial+1 := by
  obtain ⟨u,hu⟩ := optimum hn
  obtain ⟨q,rfl⟩ := rational hu
  exact ⟨q,by rw [equivalent];exact hu,lower_limit hn hu,upper_limit hn hu.1,equality hn hu,fun _ => threshold hn hu⟩
end Slope50
#print axioms Slope50.threshold
#print axioms Slope50.slope

import Check119.F51Triad
import Check119.F51Grid
import Check119.F51FourAxis
namespace F51
open P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem five (c : Case v X Y σ) (r : dim X Y=5) : False := by
  let p i := rank X Y (σ i)
  let S := univ.filter fun i => p i=2
  let D i := dual X Y (σ i)
  have hd := c.hd
  have m := c.m
  have no := c.no_five_axis r
  have pos (i) : 2 ≤ p i := Nat.lt_of_le_of_ne (c.pos _) (no _).symm
  have lo : 3 * Fintype.card I ≤ (∑ i,p i)+S.card := Q122.cost_lb p 2 pos
  have eq (i) (hi : i ∈ S) : rank X Y (σ i)=2 := (mem_filter.mp hi).2
  obtain ⟨i,hi⟩ : S.Nonempty := by
    rcases c.remaining with h|h|⟨_,_,⟨i,e⟩,_⟩
    · have := h.1;omega
    · have := h.1;omega
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have u := c.cap (σ i)
  rw [r,eq i hi] at u
  change (∑ i,p i)<d*5+9 at u
  have q : count (D i) = 3 := by
    have := count_dual X Y (σ i);have := eq i hi;unfold D;omega
  obtain ⟨j,hj,ne⟩ : ∃ j ∈ S,D i≠D j := by
    by_contra! all
    have h := shared σ c.edge (D i) q.ge S (fun j hj => (all j hj).le.trans inf_le_right)
    omega
  obtain ⟨ij,cap⟩ := five_pair c r (eq i hi) (eq j hj) ne
  change count (D i ⊓ D j) = 2 at ij
  change (∑ i,p i) < d*5+6 at cap
  have big : 2*(d-1)<S.card := by omega
  obtain ⟨k,hk,t⟩ : ∃ k ∈ S, ¬D i ⊓ D j ≤ D k := by
    by_contra! h
    exact big.not_ge (thin c S _ ij.ge fun k hk => (h k hk).trans inf_le_right)
  have ik : D i ≠ D k := fun e => t (inf_le_left.trans e.le)
  have jk : D j ≠ D k := fun e => t (inf_le_right.trans e.le)
  have e : count (K X Y)=4 := by have : dim X Y + count (K X Y)=9 := dimK X Y c.cx;omega
  obtain ⟨w,sp,wa,wb,wc⟩ := triad (D i) (D j) (D k) (K X Y)
    (base_dual c _) (base_dual c _) (base_dual c _) inf_le_left inf_le_left
    ij (five_pair c r (eq j hj) (eq k hk) jk).1 (five_pair c r (eq i hi) (eq k hk) ik).1 t e
  have g : F51Cube.Grid (F51Grid.left w) (F51Grid.right w) := by
    intro l
    fin_cases l
    · exact ⟨σ i,fun a s ns => (graph _ _).mp (wa s ns).2 a⟩
    · exact ⟨σ j,fun a s ns => (graph _ _).mp (wb s ns).2 a⟩
    exact ⟨σ k,fun a s ns => (graph _ _).mp (wc s ns).2 a⟩
  have rat := (F51Grid.split c r no w sp g).resolve_left big.not_ge
  obtain ⟨E,z⟩ := Q122.rational_field
  have cost := transfer c (rat E) z
  rw [r] at cost
  change (∑ i,p i)<d*5+0 at cost
  have := Q122.total_lb p 2 pos
  omega

theorem uniform (hd : 6 ≤ d) (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    works v := by
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := setup v alg hd bad
  obtain ⟨a,b⟩ := c.middle
  rcases (show dim X Y=3 ∨ dim X Y=4 ∨ dim X Y=5 by omega) with r|r|r
  · exact three c r
  · exact four c r
  exact five c r
open MeasureTheory
theorem threshold (hd : 6 ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ, works v} (3*d-2) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, works v} (3*d-2) := by
  have ae : ∀ᵐ v : Fin (3*d-2) × Fin d → ℝ ∂volume,works v :=
    (Q122.ae_independent _).mono (uniform hd)
  refine ⟨⟨ae.exists,?_⟩,⟨ae,?_⟩⟩
  · rintro m ⟨v,hv⟩
    exact le_of_not_gt (fun h => lower (by omega) h v hv)
  · intro m hm
    change ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, works v at hm
    obtain ⟨v,hv⟩ := hm.exists
    exact le_of_not_gt (fun h => lower (by omega) h v hv)
end F51

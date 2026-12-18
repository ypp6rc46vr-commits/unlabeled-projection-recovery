import Check119.P50PermDim
import Check119.P50Cancel
import Mathlib.LinearAlgebra.Matrix.Rank
namespace F51Plane
open P50 Equiv.Perm Module Submodule Finset
noncomputable section

abbrev H := Fin 5
abbrev Matching := H → P50.Perm 4

def Free (σ : Matching) := ∀ a, Function.Injective (fun i => σ i a)
def Even (σ : Matching) (i j : H) := sign ((σ i)⁻¹*σ j) ≠ -1

theorem even_pair (σ : Matching) : ∃ i j, i ≠ j ∧ Even σ i j := by
  by_contra! e
  have odd (i j) (ne : i≠j) : sign ((σ i)⁻¹*σ j) = -1 := not_not.mp (e i j ne)
  have z : sign ((σ 0)⁻¹*σ 2)=1 := by
    rw [show (σ 0)⁻¹*σ 2=((σ 0)⁻¹*σ 1)*((σ 1)⁻¹*σ 2) by simp [mul_assoc],
      map_mul,odd 0 1 (by decide),odd 1 2 (by decide)]
    simp
  exact (by decide : (-1 : ℤˣ) ≠ 1) ((odd 0 2 (by decide)).symm.trans z)

theorem first {σ : Matching} (f : Free σ) {i j : H} (ne : i≠j) (e : Even σ i j)
    (x y : H → ℝ) (a : ∀ k, x k=y (σ i k)) (b : ∀ k, x k=y (σ j k)) (z : x 0=0) :
    ∀ k, x k=0 ∧ y k=0 := by
  let J := L (σ i) ⊓ L (σ j)
  let u : Pair 4 := (fun _ => 1,fun _ => 1)
  have w : u≠0 := fun h => one_ne_zero (α:=ℝ) (congrArg (fun p : Pair 4 => p.1 0) h)
  have inJ : u ∈ J := ⟨(graph _ _).mpr (fun _ => rfl),(graph _ _).mpr (fun _ => rfl)⟩
  have le : span ℝ {u} ≤ J := (span_singleton_le_iff_mem _ _).mpr inJ
  have d := finrank_mono le
  rw [finrank_span_singleton w] at d
  obtain ⟨up,odd⟩ := P50Perm.disjoint_five (σ i) (σ j) (fun k same => ne (f k same))
  have n : finrank ℝ J ≠ 2 := fun h => e (odd h)
  have m : span ℝ {u} = J := eq_of_le_of_finrank_eq le (by
    rw [finrank_span_singleton w]
    change finrank ℝ J ≤ 2 at up
    omega)
  have inside : (x,y) ∈ J := ⟨(graph _ _).mpr a,(graph _ _).mpr b⟩
  rw [←m] at inside
  obtain ⟨r,hr⟩ := mem_span_singleton.mp inside
  have zero : r=0 := by
    have q := congrArg (fun p : Pair 4 => p.1 0) hr
    simpa [u,z] using q
  rw [zero,zero_smul] at hr
  intro k
  exact ⟨congrArg (fun p : Pair 4 => p.1 k) hr.symm,congrArg (fun p : Pair 4 => p.2 k) hr.symm⟩

theorem second {σ : Matching} (f : Free σ) {i j : H} (ne : i≠j)
    (x y : H → ℝ) (b : ∀ u, u≠i → u≠j → ∀ k, x k=y (σ u k)) (z : x 0=0) :
    ∀ k, x k=0 ∧ y k=0 := by
  let S := (univ.erase i).erase j
  have h : S.card = 3 := by
    simp [S,card_erase_of_mem,ne.symm,H]
  let T (k : H) := S.image (fun u => σ u k)
  have ht (k) : (T k).card = 3 := (card_image_of_injective S (f k)).trans h
  have p (k l) (hl : l ∈ T k) : x k=y l := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    obtain ⟨a,c⟩ := mem_erase.mp hu
    exact b u (mem_erase.mp c).1 a k
  have xx (k) : x k=0 := by
    have q := card_union_add_card_inter (T k) (T 0)
    rw [ht,ht] at q
    have u : (T k ∪ T 0).card ≤ 5 := (card_le_univ _).trans_eq (Fintype.card_fin 5)
    obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0 < (T k ∩ T 0).card)
    exact (p k l (mem_inter.mp hl).1).trans ((p 0 l (mem_inter.mp hl).2).symm.trans z)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < S.card)
  intro k
  refine ⟨xx k,?_⟩
  obtain ⟨l,rfl⟩ := (σ u).surjective k
  exact (p l _ (mem_image_of_mem _ hu)).symm.trans (xx _)

end
end F51Plane
#print axioms F51Plane.even_pair
#print axioms F51Plane.first
#print axioms F51Plane.second

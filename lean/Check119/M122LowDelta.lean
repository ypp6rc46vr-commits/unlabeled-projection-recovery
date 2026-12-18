import Check119.M122LowCells
import Mathlib.Algebra.BigOperators.Fin
noncomputable section
namespace M122Low
open Polynomial Module Finset
open scoped Classical
variable {K : Type} [Field K] {D a : ℕ} {R C' : Fin 3 → K[X]} {J : Submodule K K[X]}
    {e : Fin 3 → Fin 3 → ℕ} {h H : Fin 3 → Fin 3 → K[X]}

def pair (x : Fin 3 → K[X]) := x 0*x 1 + x 1*x 2 + x 2*x 0
def delta (R C' : Fin 3 → K[X]) := pair R - pair C'
theorem shift (eq : ∑ i, R i = ∑ i, C' i) (z : K[X]) :
    delta R C' = delta (fun i => R i-z) (fun i => C' i-z) := by
  have ep (x : Fin 3 → K[X]) :
      pair (fun i => x i-z) = pair x - 2*z*(∑ i, x i) + 3*z^2 := by
    simp [pair,Fin.sum_univ_succ]
    ring
  rw [delta,delta,ep,ep,eq]
  ring

theorem split (g : K[X]) (r c : Fin 3 → K[X]) :
    delta (fun i => g*r i) (fun i => g*c i) = g^2 * delta r c := by
  unfold delta pair
  ring

theorem pair_degree (x : Fin 3 → K[X]) (h : ∀ i, (x i).natDegree ≤ a) :
    (pair x).natDegree ≤ a+a := by
  have t (i j) : (x i*x j).natDegree ≤ a+a :=
    (natDegree_mul_le ..).trans (Nat.add_le_add (h i) (h j))
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le (t _ _) (t _ _))) (t _ _))

theorem double_factor (eq : ∑ i, R i = ∑ i, C' i) {g : K[X]}
    (all : ∀ i j, R i - C' j ∈ common g a) :
    ∃ q : K[X], q.natDegree ≤ a+a ∧ delta R C' = g^2*q := by
  have hc (j : Fin 3) : C' j - C' 0 ∈ common g a := by
    rw [show C' j - C' 0 = (R 0 - C' 0) - (R 0 - C' j) by abel]
    exact (common g a).sub_mem (all _ _) (all _ _)
  choose r hr er using fun i => mem_common.mp (all i 0)
  choose c hh ec using fun i => mem_common.mp (hc i)
  refine ⟨delta r c,(natDegree_sub_le ..).trans
    (max_le (pair_degree _ hr) (pair_degree _ hh)),?_⟩
  rw [shift eq (C' 0),← split]
  simp only [er,ec]

theorem root_bound {g q p : K[X]} (nz : p ≠ 0) (eq : p = g^2*q) :
    p.roots.toFinset.card ≤ g.natDegree + q.natDegree := by
  have n : g*q ≠ 0 := by
    intro e
    apply nz;rw [eq,sq,mul_assoc,e,mul_zero]
  have sub : p.roots.toFinset ⊆ (g*q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def,eq,eval_mul,eval_pow] at hx
    rw [Multiset.mem_toFinset,mem_roots n,IsRoot.def,eval_mul]
    rcases mul_eq_zero.mp hx with a|b
    · rw [show g.eval x = 0 from by_contra (fun hx => pow_ne_zero 2 hx a),zero_mul]
    · rw [b,mul_zero]
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_mul_le ..)))

variable [FiniteDimensional K J]
theorem bound (A : Cells D R C' J e h H) (hd : 2 ≤ D) (low : finrank K J ≤ 3)
    (eq : ∑ i, R i = ∑ i, C' i) (nz : delta R C' ≠ 0) :
    (delta R C').roots.toFinset.card ≤ 2*D+2 := by
  obtain ⟨g,a,_,ha,nd,all⟩ := factor A hd low
  obtain ⟨q,hq,fac⟩ := double_factor eq all
  have := root_bound nz fac
  omega

theorem rank_four (A : Cells D R C' J e h H) (hd : 2 ≤ D)
    (eq : ∑ i, R i = ∑ i, C' i) (nz : delta R C' ≠ 0)
    (large : 3*D+1 ≤ (delta R C').roots.toFinset.card) : 4 ≤ finrank K J := by
  by_contra! low
  have := bound A hd (by omega) eq nz
  omega

theorem rank_at (A : Cells D R C' J e h H) (hd : 2 ≤ D)
    (eq : ∑ i, R i = ∑ i, C' i) (nz : delta R C' ≠ 0)
    (x : Fin (3*D+1) → K) (inj : Function.Injective x)
    (zeros : ∀ i, (delta R C').eval (x i) = 0) : 4 ≤ finrank K J := by
  apply rank_four A hd eq nz
  have sub : univ.image x ⊆ (delta R C').roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (zeros i))
  simpa [card_image_of_injective _ inj] using card_le_card sub
end M122Low
#print axioms M122Low.double_factor
#print axioms M122Low.root_bound
#print axioms M122Low.bound
#print axioms M122Low.rank_four
#print axioms M122Low.rank_at

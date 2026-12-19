import Check119.Q122CountSpace
namespace Q122Count
noncomputable section
open Finset Equiv Module Cube122
variable {I : Type} [Fintype I] {d : ℕ}
  {X Y : S → Space d} {σ : I → Perm S}

def equations (X Y : S → Space d) (s : Perm S) : (S → ℝ) →ₗ[ℝ] ℝ × line X Y s where
  toFun a := (∑ j,a j,⟨∑ j,a j • (Y (s j)-X j),Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f:=fun i => Y (s i)-X i) j))⟩)
  map_add' u v := by ext <;> simp [add_smul,sum_add_distrib]
  map_smul' c v := by ext <;> simp [smul_sum,smul_smul,mul_sum,mul_assoc]

theorem weights (s : Perm S) (lo : finrank ℝ (line X Y s) ≤ 2) :
    ∃ a : S → ℝ, a ≠ 0 ∧ (∑ j, a j) = 0 ∧ ∑ j, a j • (Y (s j)-X j) = 0 := by
  let F := equations X Y s
  have n : ¬ Function.Injective F := by
    intro i
    have k := LinearMap.finrank_le_finrank_of_injective i
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin] at k
    exact (by norm_num : ¬4 ≤ 1+2) (k.trans (Nat.add_le_add_left lo 1))
  rw [injective_iff_map_eq_zero] at n
  push Not at n
  obtain ⟨a,h,nz⟩ := n
  exact ⟨a,nz,congrArg Prod.fst h,congrArg Subtype.val (congrArg Prod.snd h)⟩

theorem witness (s : Perm S) (lo : finrank ℝ (line X Y s) ≤ 2) :
    ∃ c : relation X Y, c ≠ 0 ∧ ∀ j, c.val.1 j = - c.val.2 (s j) := by
  obtain ⟨a,nz,zero,k⟩ := weights s lo
  let b := fun j => - a (s.symm j)
  have e (j) : b (s j) = -a j := by simp [b]
  have mem : (a,b) ∈ relation X Y := by
    constructor
    · apply LinearMap.mem_ker.mpr
      exact Prod.ext zero (by
        change ∑ j, b j = 0
        simp [b,sum_neg_distrib,Equiv.sum_comp s.symm a,zero])
    apply LinearMap.mem_ker.mpr
    change (∑ j, a j • X j) + (∑ j, b j • Y j) = 0
    have eq : ∑ j, b j • Y j = -∑ j, a j • Y (s j) := by
      rw [← sum_neg_distrib]
      symm
      exact Fintype.sum_equiv s _ _ (fun j => by rw [e,neg_smul])
    simp only [smul_sub,sum_sub_distrib] at k
    rw [eq,sub_eq_zero.mp k,add_neg_cancel]
  exact ⟨⟨(a,b),mem⟩,fun h => nz (congrArg Prod.fst (congrArg Subtype.val h)),fun j => by
    change a j = -b (s j);rw [e,neg_neg]⟩
end
end Q122Count
#print axioms Q122Count.weights
#print axioms Q122Count.witness

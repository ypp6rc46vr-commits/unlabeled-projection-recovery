import Check119.P50Formal
import Check119.P50PermCycles
namespace P50Perm
open Finset Equiv Equiv.Perm Module
noncomputable section

variable {n : ℕ} (p : P50.Perm n)
def fixes := univ.filter (fun x => p x=x)
abbrev Idx := (↥p.cycleFactorsFinset) ⊕ (↥(fixes p))

def idx (x : Fin (n+1)) : Idx p :=
  if h : p x=x then Sum.inr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  else Sum.inl ⟨p.cycleOf x,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

theorem idx_surj : Function.Surjective (idx p) := by
  rintro (⟨c,h⟩|⟨x,h⟩)
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < c.support.card by
      have := (mem_cycleFactorsFinset_iff.mp h).1.two_le_card_support
      omega)
    have eq := (eq_cycleOf_of_mem_cycleFactorsFinset_iff p c h x).mpr hx
    have move : p x≠x := mem_support.mp (mem_cycleFactorsFinset_support_le h hx)
    refine ⟨x,?_⟩
    rw [idx,dif_neg move]
    exact congrArg Sum.inl (Subtype.ext eq.symm)
  refine ⟨x,?_⟩
  rw [idx,dif_pos (mem_filter.mp h).2]

theorem idx_apply (x : Fin (n+1)) : idx p (p x) = idx p x := by
  by_cases hx : p x=x
  · rw [hx]
  have hs : p.SameCycle (p x) x := sameCycle_apply_left.mpr (SameCycle.refl _ _)
  rw [idx,idx,dif_neg (show p (p x) ≠ p x from fun z => hx (p.injective z)),dif_neg hx]
  exact congrArg Sum.inl (Subtype.ext hs.cycleOf_eq)

theorem idx_fiber {x y : Fin (n+1)} (h : idx p x = idx p y) : p.SameCycle x y := by
  unfold idx at h
  split at h <;> split at h
  · have t := congrArg Subtype.val (Sum.inr.inj h)
    change x=y at t
    rw [t]
  · contradiction
  · contradiction
  rename_i u v
  exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr u) (mem_support.mpr v)).mpr
    (congrArg Subtype.val (Sum.inl.inj h))

theorem idx_const (f : P50.Coef n) (inv : ∀ i, f (p i)=f i)
    {x y : Fin (n+1)} (h : idx p x = idx p y) : f x=f y := by
  obtain ⟨k,hk⟩ := (idx_fiber p h).exists_nat_pow_eq
  rw [←hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply,inv,ih]

theorem idx_card : Fintype.card (Idx p) = p.cycleType.card + (fixes p).card := by
  simp [Idx,cycleType]

end
end P50Perm
#print axioms P50Perm.idx_surj
#print axioms P50Perm.idx_apply
#print axioms P50Perm.idx_fiber
#print axioms P50Perm.idx_const
#print axioms P50Perm.idx_card

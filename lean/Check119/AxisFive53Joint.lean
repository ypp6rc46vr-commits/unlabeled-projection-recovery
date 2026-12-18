import Check119.AxisFive53Blocks
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000
namespace AxisFive53
open Seven53 P50 P50Perm Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6} {g h l : Perm 6}

theorem agree (sep : ∀ i,g i≠l i)
    {C : Finset (Fin 7)} (size : C.card=3) (inv : ∀ i ∈ C,(g⁻¹*l) i ∈ C)
    {i j} (hi : i ∈ C) (hj : j ∈ C) : idx (g⁻¹*l) i=idx (g⁻¹*l) j := by
  by_contra n
  let p := g⁻¹*l
  let A : Finset (Fin 7) := {p i,i}
  let B : Finset (Fin 7) := {p j,j}
  have a : A ⊆ C := insert_subset (inv i hi) (singleton_subset_iff.mpr hi)
  have b : B ⊆ C := insert_subset (inv j hj) (singleton_subset_iff.mpr hj)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have eq (t : Fin 7) (m : k ∈ ({p t,t} : Finset _)) : idx p k=idx p t := by
      rcases mem_insert.mp m with e|e
      · rw [e,idx_apply]
      rw [mem_singleton.mp e]
    exact n ((eq i hk).symm.trans (eq j hk'))
  have q := card_le_card (union_subset a b)
  rw [card_union_of_disjoint dis,show A.card=2 from card_pair (moved sep i),
    show B.card=2 from card_pair (moved sep j),size] at q
  omega

theorem escape (sep : ∀ i,g i≠l i) (cl : count (L g ⊓ L l)=3)
    (ch : count (L g ⊓ L h)=3)
    {a b t : Idx (g⁻¹*h)} (all : ∀ x,x=a ∨ x=b ∨ x=t)
    (ct : (block (g⁻¹*h) t).card=3)
    {i j} (ia : idx (g⁻¹*h) i=a) (jb : idx (g⁻¹*h) j=b)
    (u : idx (g⁻¹*h) ((g⁻¹*l) i) ≠ a) (w : idx (g⁻¹*h) ((g⁻¹*l) j) ≠ b)
    (dim : count ((L g ⊓ L h) ⊔ (L g ⊓ L l)) ≤ 4)
    {m n} (hm : idx (g⁻¹*h) m=t) (hn : idx (g⁻¹*h) n=t) :
    idx (g⁻¹*l) m = idx (g⁻¹*l) n := by
  apply agree sep ct _ (memB.mpr hm) (memB.mpr hn)
  intro k hk
  by_contra nk
  have sub : (L g ⊓ L h) ⊓ (L g ⊓ L l) ≤ base := by
    intro x hx
    obtain ⟨xh,xl⟩ := hx
    have inv (z) : x.1 ((g⁻¹*l) z) = x.1 z := constant xl (idx_apply _ z)
    rw [←joint_range] at xh
    obtain ⟨f,rfl⟩ := xh
    change ∀ z,f (idx (g⁻¹*h) ((g⁻¹*l) z)) = f (idx (g⁻¹*h) z) at inv
    have ab : f a=f b := by
      have l₁ := inv i
      have l₂ := inv j
      rw [ia] at l₁
      rw [jb] at l₂
      rcases all (idx (g⁻¹*h) ((g⁻¹*l) i)) with e|e|e
      · exact (u e).elim
      · rw [e] at l₁;exact l₁.symm
      rw [e] at l₁
      rcases all (idx (g⁻¹*h) ((g⁻¹*l) j)) with e'|e'|e'
      · rw [e'] at l₂; exact l₂
      · exact (w e').elim
      rw [e'] at l₂
      exact l₁.symm.trans l₂
    have ta : f t=f a := by
      have z := inv k
      rw [memB.mp hk] at z
      rcases all (idx (g⁻¹*h) ((g⁻¹*l) k)) with e|e|e
      · rw [e] at z;exact z.symm
      · rw [e] at z;exact z.symm.trans ab.symm
      exact (nk (memB.mpr e)).elim
    have eq (q) : f q=f a := by rcases all q with rfl|rfl|rfl; exact rfl; exact ab.symm; exact ta
    apply mem_span_singleton.mpr
    refine ⟨f a,Prod.ext ?_ ?_⟩
    · funext z
      change f a * 1 = f (idx (g⁻¹*h) z)
      rw [mul_one];exact (eq _).symm
    funext z
    change f a * 1 = f (idx (g⁻¹*h) (g.symm z))
    rw [mul_one];exact (eq _).symm
  have low := mono sub
  have dim' : count ((L g ⊓ L h) ⊔ (L g ⊓ L l)) + count ((L g ⊓ L h) ⊓ (L g ⊓ L l)) =
      count (L g ⊓ L h) + count (L g ⊓ L l) := finrank_sup_add_finrank_inf_eq _ _
  have : count base=1 := base_dim
  omega

end
end AxisFive53
#print axioms AxisFive53.agree
#print axioms AxisFive53.escape

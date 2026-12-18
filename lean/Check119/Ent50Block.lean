import Check119.Ent50Gain
namespace Ent50
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]
variable [Nonempty I]

theorem blocks (a b : Setoid I) (ab : a ≤ b) (p : Equiv.Perm I) (inv : Function.Involutive p)
    (hb : ∀ i,b.r i (p i)) (ha : ∀ i,¬a.r i (p i))
    (low : mass b-mass a < 1+1/(Fintype.card I:ℝ)) (i j : I) :
    b.r i j ↔ a.r i j ∨ a.r (p i) j := by
  have sub : ∀ {x y}, a.r x y → b.r x y := Setoid.le_def.mp ab
  have tr := transverse a b ab p hb ha low
  constructor
  · intro e
    by_contra! no
    have off (k) (x : ¬a.r i k) (y : ¬a.r (p i) k) : k ∉ cell a i ∪ (cell a i).image p := by
      intro hk
      rcases mem_union.mp hk with u|u
      · exact x (mem_cell.mp u)
      obtain ⟨t,ht,rfl⟩ := mem_image.mp u
      exact y (tr _ _ (mem_cell.mp ht))
    have jm := off j no.1 no.2
    have pm := off (p j) (fun h => no.2 (by simpa only [inv j] using tr _ _ h))
      (fun h => no.1 (by simpa only [inv i,inv j] using tr _ _ h))
    have ne : j≠p j := fun z => ha j (by rw [←z])
    let S := cell a i ∪ (cell a i).image p
    have s : S ⊆ cell b i := by
      intro k hk
      rcases mem_union.mp hk with u|u
      · exact mem_cell.mpr (sub (mem_cell.mp u))
      obtain ⟨t,ht,rfl⟩ := mem_image.mp u
      exact mem_cell.mpr (b.iseqv.trans (sub (mem_cell.mp ht)) (hb t))
    have m : insert j (insert (p j) S) ⊆ cell b i := insert_subset (mem_cell.mpr e)
      (insert_subset (mem_cell.mpr (b.iseqv.trans e (hb j))) s)
    have big := card_le_card m
    have dis : Disjoint (cell a i) ((cell a i).image p) := by
      rw [disjoint_left]
      intro t x y
      obtain ⟨r,hr,rfl⟩ := mem_image.mp y
      exact ha r (a.iseqv.trans (a.iseqv.symm (mem_cell.mp hr)) (mem_cell.mp x))
    have sizeS : S.card = 2*(cell a i).card := by
      unfold S;rw [card_union_of_disjoint dis,card_image_of_injective _ p.injective,two_mul]
    rw [card_insert_of_notMem (show j ∉ insert (p j) S by simpa only [mem_insert,ne,false_or] using jm),
      card_insert_of_notMem pm,sizeS] at big
    have z := gain_upper ab p hb ha low i
    omega
  rintro (h|h)
  · exact sub h
  exact b.iseqv.trans (hb i) (sub h)

variable {V : Type} [AddCommGroup V] [Module ℝ V] (X : I → V)

theorem exact_pair (W : Submodule ℝ V) (inj : Function.Injective X)
    (p : Equiv.Perm I) (inv : Function.Involutive p)
    (hb : ∀ i, X i-X (p i) ∈ W) (ha : ∀ i, X i ≠ X (p i))
    (low : f X W < 1+1/(Fintype.card I:ℝ)) (i j : I) :
    X i-X j ∈ W ↔ j=i ∨ j=p i := by
  have z := blocks (rel X ⊥) (rel X W) (rel_mono X bot_le) p inv hb
    (fun k h => ha k ((rel_bot X _ _).mp h)) low i j
  rw [rel_bot,rel_bot,inj.eq_iff,inj.eq_iff] at z
  exact z.trans (or_congr eq_comm eq_comm)

theorem rigid_shift (H U : Submodule ℝ V) (triv : H ⊓ U = ⊥) (p : Equiv.Perm I)
    (hb : ∀ i, X i-X (p i) ∈ U) (ha : ∀ i, X i≠X (p i))
    (low : f X (H⊔U) - f X H < 1+1/(Fintype.card I:ℝ))
    (i j : I) (same : X i-X j ∈ H) : X i-X (p i) = X j-X (p j) := by
  have h := transverse (rel X H) (rel X (H⊔U)) (rel_mono X le_sup_left) p
    (fun k => (le_sup_right : U ≤ H ⊔ U) (hb k)) (fun k u => ha k (sub_eq_zero.mp
      (Submodule.mem_bot ℝ |>.mp (triv ▸ (show X k - X (p k) ∈ H ⊓ U from ⟨u,hb k⟩)))))
    (by unfold f at low;linarith) i j same
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot ℝ).mp
  rw [←triv]
  refine ⟨?_,U.sub_mem (hb i) (hb j)⟩
  rw [sub_sub_sub_comm]
  exact H.sub_mem same h

end
end Ent50
#print axioms Ent50.blocks
#print axioms Ent50.exact_pair
#print axioms Ent50.rigid_shift

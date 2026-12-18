import Check119.Direct52Many
set_option maxHeartbeats 1600000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}
variable {I : Type} {n : ℕ} {v : I × Fin d → ℝ} {X Y : Fin n → Vec d}
  {g : Fin q → Equiv.Perm (Fin n)}
variable {α : Type} [Fintype α] [DecidableEq α] {x y : Fin n → Fin q → α} {e : α → Vec d}

open DirectBox52
variable {o a b : Fin q → α}

theorem Grid.rational (w : Grid X Y g α e x y) (c : Config v X Y g)
    (tr : ∀ j,vals (weight x y) j={o j,a j,b j}) (i k) :
    X i-Y k ∈ span ℚ (Set.range (Sum.elim (side (fun _ => e) o a) (side (fun _ => e) o b))) := by
  let H := span ℚ (Set.range (Sum.elim (side (fun _ => e) o a) (side (fun _ => e) o b)))
  have inside (j) (z) (hz : z ∈ vals (weight x y) j) : e z-e (o j) ∈ H := by
    rw [tr] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · simp
    · exact subset_span ⟨Sum.inl j,rfl⟩
    exact subset_span ⟨Sum.inr j,rfl⟩
  rw [w.rep,decode,decode,←sum_sub_distrib]
  apply H.sum_mem
  intro j _
  simpa only [sub_sub_sub_cancel_right] using
    H.sub_mem (inside j _ (w.labels c j i).1) (inside j _ (w.labels c j k).2)

theorem Config.basis {u : Fin q ⊕ Fin q → Vec d} (c : Config v X Y g)
    (mem : ∀ i k,X i-Y k ∈ span ℚ (Set.range u)) : LinearIndependent ℝ u := by
  have le : (⨆ j,plane X Y (g j)) ≤ span ℝ (Set.range u) := by
    refine iSup_le fun j => span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact span_subset_span ℚ ℝ _ (mem i (g j i))
  have lower := finrank_mono le
  rw [c.full] at lower
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  refine le_antisymm ?_ (finrank_range_le_card _)
  rw [Fintype.card_sum,Fintype.card_fin,←two_mul]
  exact lower

theorem Grid.evaluate (w : Grid X Y g α e x y) (p : Equiv.Perm (Fin n))
    (l : Form d) (zero : plane X Y p ≤ LinearMap.ker l) :
    (∑ z,(weight x y z:ℝ) * Real.exp (l (decode (fun _ => e) z)))=0 := by
  let f := fun z : Fin q → α => Real.exp (l (decode (fun _ => e) z))
  simp only [weight,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
  rw [total_test x f,total_test y f,sub_eq_zero]
  apply Fintype.sum_equiv p
  intro i
  have t : l (X i-Y (p i))=0 := zero (subset_span (Set.mem_range_self i))
  rw [w.rep,map_sub,sub_eq_zero] at t
  exact congrArg Real.exp t

theorem Grid.bound [Fintype I] (w : Grid X Y g α e x y) (c : Config v X Y g)
    (hq : 3 ≤ q) (hd : 2 ≤ d) (alg : AlgebraicIndependent ℚ v)
    (s : ℤ) (nz : s.natAbs=1)
    (eq : ∀ z,weight x y z=s*(box o a z-box o b z))
    (tr : ∀ j,vals (weight x y) j={o j,a j,b j}) :
    Fintype.card I ≤ q*(d-1)+1 := by
  have agree : ∀ i,∃ p : Equiv.Perm (Fin n),∀ j,Tri119.proj v (X j) i=Tri119.proj v (Y (p j)) i :=
    c.agree
  choose p hp using agree
  let U := fun i => Set.range fun j => X j-Y (p i j)
  have mem := w.rational c tr
  refine budget hq hd v alg (c.basis mem) U ?_ ?_ ?_
  · intro i
    rintro _ ⟨j,rfl⟩
    exact mem _ _
  · intro i
    rintro _ ⟨j,rfl⟩
    change (X j-Y (p i j)) ⬝ᵥ (fun k => v (i,k))=0
    rw [dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (hp i j)
  exact fun i => balance o a b (fun _ => e) _ s nz eq _ (w.evaluate (p i))
end Direct52

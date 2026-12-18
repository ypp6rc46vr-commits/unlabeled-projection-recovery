import Check119.Direct52Array
import Check119.DirectBox52Main
set_option maxHeartbeats 1000000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}
variable {I : Type} {n : ℕ} {v : I × Fin d → ℝ} {X Y : Fin n → Vec d}
  {g : Fin q → Equiv.Perm (Fin n)}
variable {α : Type} [Fintype α] [DecidableEq α] {x y : Fin n → Fin q → α} {e : α → Vec d}

open DirectBox52

omit [Fintype α] [DecidableEq α] in
theorem Grid.exactly (w : Grid X Y g α e x y) (j i) :
    X i-Y (g j i)=e (x i j)-e (y (g j i) j) := by
  rw [w.rep,decode,decode,←sum_sub_distrib,sum_eq_single j]
  · intro l _ ne
    rw [w.frozen j i l ne,sub_self]
  simp

theorem Grid.many (w : Grid X Y g α e x y) (c : Config v X Y g) (hn : 0<n) (j) :
    3 ≤ (vals (weight x y) j).card := by
  let A := vals (weight x y) j
  let o := x ⟨0,hn⟩ j
  have om : o ∈ A := (w.labels c j _).1
  let B := A.erase o
  let f : ↥B → Vec d := fun u => e u.val-e o
  let D := span ℝ (Set.range f)
  have mem (u) (hu : u ∈ A) : e u-e o ∈ D := by
    by_cases eq : u=o
    · simp [eq]
    exact subset_span ⟨⟨u,mem_erase.mpr ⟨eq,hu⟩⟩,rfl⟩
  have le : plane X Y (g j) ≤ D := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change X i-Y (g j i) ∈ D
    rw [w.exactly]
    simpa using D.sub_mem (mem _ (w.labels c j i).1) (mem _ (w.labels c j (g j i)).2)
  have up : finrank ℝ D ≤ Fintype.card B := finrank_range_le_card f
  rw [Fintype.card_coe,show B=A.erase o from rfl,card_erase_of_mem om] at up
  have r := finrank_mono le
  rw [c.two] at r
  change 3 ≤ A.card
  omega

omit [Fintype α] in
theorem once (x : Fin n → Fin q → α) (u : ∀ i,freq x (x i) ≤ 1) : Function.Injective x := by
  intro i k t
  by_contra ne
  exact (u i).not_gt (one_lt_card_iff_nontrivial.mpr ⟨i,by simp,k,by simp [t],ne⟩)

omit [Fintype α] in
theorem Grid.distinct (w : Grid X Y g α e x y) (c : Config v X Y g)
    (u : ∀ z,(weight x y z).natAbs ≤ 1) : Function.Injective X ∧ Function.Injective Y := by
  have ix := once x (fun i => by have := w.norm c (x i);have := u (x i);omega)
  have iy := once y (fun i => by have := w.norm c (y i);have := u (y i);omega)
  exact ⟨fun i k eq => ix (w.sameX i k eq),fun i k eq => iy (w.sameY i k eq)⟩
end Direct52

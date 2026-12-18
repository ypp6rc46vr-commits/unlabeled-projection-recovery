import Check119.Q122Prices
import Check119.Q122CountHigh
import Check119.Q122Two
import Check119.Q122Rect
namespace Q122
open Cube122 Module Finset Algebra Tri119
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : S → Space d} {v : I × Fin d → ℝ}
  {σ : I → Equiv.Perm S}

theorem dir_cap (sp : Spark v) (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (off : ∀ a b,X a≠Y b) (s : Equiv.Perm S) :
    (univ.filter fun i => line X Y (σ i) = line X Y s).card ≤ d-1 ∨
    finrank ℝ (line X Y s) ≠ 1 := by
  by_cases z : finrank ℝ (line X Y s) = 1
  · left
    apply Q122Count.lineBound sp h (lead X Y s) (lead_ne off s)
    intro i hi
    have e := (mem_filter.mp hi).2
    have u : lead X Y s ∈ Submodule.span ℝ {lead X Y (σ i)} := by
      rw [span_eq off (e.symm ▸ z),e,←span_eq off z]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp u
    refine ⟨0,-c,?_⟩
    rw [←hc,neg_smul,←smul_neg,neg_sub];rfl
  exact Or.inr z

theorem exclude (hd : 3 ≤ d) (m : Fintype.card I = 3*d-2)
    (alg : AlgebraicIndependent ℚ v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (off : ∀ a b,X a≠Y b) (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0)
    (edge : ∀ j k, (univ.filter fun i => σ i j = k).card ≤ d-1) : False := by
  let r := finrank ℝ (Img X Y)
  let k i := finrank ℝ (line X Y (σ i))
  have sp := Q122Count.spark_of_independent v alg
  have rk : 3 ≤ r := by
    by_contra! t
    exact Two122.exclude hd m alg h off (by exact Nat.le_of_lt_succ t)
  have pos (i) : 1 ≤ k i := by
    have mem : lead X Y (σ i) ∈ line X Y (σ i) :=
      Submodule.subset_span (Set.mem_range_self (f:=fun j => Y (σ i j)-X j) 0)
    exact finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_,mem⟩,fun e =>
      lead_ne off (σ i) (congrArg Subtype.val e)⟩
  apply reject k hd m rk pos (fun i => budget alg h off cx cy (σ i))
  · intro t
    obtain ⟨u,w⟩ := isotropic X Y cx cy (moments v alg t m X Y σ h)
    exact ⟨u,fun eq => pay alg h off (w eq)⟩
  · let T := univ.filter (fun i => k i=1)
    let D (i) := univ.filter (fun j => line X Y (σ j) = line X Y (σ i))
    have bound (i) (hi : i ∈ T) : (D i).card ≤ d-1 :=
      (dir_cap sp h off (σ i)).resolve_right (not_not.mpr (mem_filter.mp hi).2)
    rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
    · change T.card ≤ _;rw [e];simp
    by_cases sub : T ⊆ D i
    · exact (card_le_card sub).trans (bound i hi)
    obtain ⟨j,hj,ne⟩ := not_subset.mp sub
    have st : line X Y (σ i) ≠ line X Y (σ j) :=
      fun e => ne (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
    have ab := (mem_filter.mp hi).2
    have ac := (mem_filter.mp hj).2
    have cover : T ⊆ D i ∪ D j := by
      intro l hl
      by_contra bad
      have a : line X Y (σ i) ≠ line X Y (σ l) :=
        fun t => bad (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t.symm⟩))
      have b : line X Y (σ j) ≠ line X Y (σ l) :=
        fun t => bad (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,t.symm⟩))
      exact Cube122.exclude (by omega) m sp h rk cx off ab ac (mem_filter.mp hl).2 st a b
    have z : T.card ≤ 2*(d-1) :=
      (card_le_card cover).trans ((card_union_le _ _).trans (by have := bound i hi;have := bound j hj;omega))
    have cost : 4*d-2 ≤ ∑ i,k i := by
      have y := cost_lb k 1 pos
      change 2*Fintype.card I ≤ (∑ i,k i)+T.card at y
      omega
    exact False.elim (Rect122.exclude hd alg h rk cx off ab ac st cost
      (fun eq => moments v alg (.inl eq) m X Y σ h))
  · intro t
    exact Q122Count.fewLow t cx cy edge _ (fun i hi => (show k i = 2 from (mem_filter.mp hi).2).le)
end Q122
#print axioms Q122.exclude

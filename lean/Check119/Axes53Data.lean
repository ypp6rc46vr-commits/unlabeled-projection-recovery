import Check119.Axes53Test
import Mathlib.LinearAlgebra.Projection
set_option maxHeartbeats 1800000
namespace AxisThree53
open P50 Finset Submodule Module Direct52
open scoped Classical
variable {d : ℕ} {X Y : Fin 7 → Vec d} {g : Fin 3 → Equiv.Perm (Fin 7)}
variable {α : Type} [Fintype α] [DecidableEq α] {x y : Fin 7 → Fin 3 → α} {e : α → Vec d}


structure Witness (X Y : Fin 7 → Vec d) (g : Fin 3 → Equiv.Perm (Fin 7))
    (u : Fin 3 → Vec d) (z : Fin 3 → ℝ) : Prop where
  nz : ∀ i,u i ≠ 0
  basis : ∀ i,span ℝ {u i}=plane X Y (g i)
  mult : ∀ i,z i≠0 ∧ z i≠1
  coef : ∀ (E : IntermediateField ℚ ℝ), (∀ j,z j ∈ E) →
    ∀ i k,X i-Y k ∈ span E (Set.range u)
  all : ∀ (p : Vec d →ₗ[ℝ] Vec d) (t : Equiv.Perm (Fin 7)), (∀ i,p (X i-Y (t i))=0) →
    ∀ f : Vec d → ℝ,Box53.alt f (fun i => p (u i))=Box53.alt f (fun i => p (z i • u i))

theorem realize (c : Axes X Y g) : ∃ u z,Witness X Y g u z := by
  obtain ⟨α,fa,e,x,y,w,m,n⟩ := grid c (by decide)
  letI := fa
  let T := weight x y
  have sz : DirectBox52.mass T=14 := total_mass w c
  have nz : ∃ i,T i≠0 := by
    by_contra! all
    simp [DirectBox52.mass,all] at sz
  obtain ⟨_,_,o,a,b,s,ns,tri,rep,vals⟩ := DirectBox52.classify T nz w.zero (three w c)
    (by rw [sz,Fintype.card_fin];decide)
  have valid (j) (r) (hr : r ∈ DirectBox52.vals T j) : e r ∈ plane X Y (g j) := by
    obtain ⟨l,t,rfl⟩ := DirectBox52.mem_vals.mp hr
    by_cases h : ∃ i,x i=l
    · obtain ⟨i,rfl⟩ := h;exact m _ _
    by_cases h' : ∃ i,y i=l
    · obtain ⟨i,rfl⟩ := h';exact n _ _
    simp [T,weight,missing x l (not_exists.mp h),missing y l (not_exists.mp h')] at t
  let u := fun j => e (a j)-e (o j)
  let r := fun j => e (b j)-e (o j)
  have un (j) : u j≠0 := sub_ne_zero.mpr (w.inj.ne (tri j).1.symm)
  have rn (j) : r j≠0 := sub_ne_zero.mpr (w.inj.ne (tri j).2.1.symm)
  have om (j) := valid j (o j) (by rw [vals];simp)
  have basis (j) : span ℝ {u j}=plane X Y (g j) := by
    apply eq_of_le_of_finrank_eq
    · exact (span_singleton_le_iff_mem _ _).mpr ((plane X Y (g j)).sub_mem
        (valid j (a j) (by rw [vals];simp)) (om j))
    rw [finrank_span_singleton (un j),c.unit]
  have inc (j) : r j ∈ span ℝ {u j} := by
    rw [basis]
    exact (plane X Y (g j)).sub_mem (valid _ _ (by rw [vals];simp)) (om j)
  choose z hz using fun j => mem_span_singleton.mp (inc j)
  refine ⟨u,z,un,basis,?_,?_,?_⟩
  · intro j
    constructor
    · intro y
      exact rn j (by rw [←hz,y,zero_smul])
    intro y
    have q := hz j
    rw [y,one_smul] at q
    exact (tri j).2.2 (w.inj (sub_left_inj.mp q))
  · intro E mem i k
    let U := span E (Set.range u)
    have inside (j) (v) (hv : v ∈ DirectBox52.vals T j) : e v-e (o j) ∈ U := by
      rw [vals] at hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · simp
      · exact subset_span (Set.mem_range_self j)
      change r j ∈ U
      rw [←hz]
      exact U.smul_mem (⟨z j,mem j⟩ : E) (subset_span (Set.mem_range_self j))
    rw [w.rep,decode,decode,←sum_sub_distrib]
    apply U.sum_mem
    intro j _
    simpa using U.sub_mem (inside _ _ (labels w c j i).1) (inside _ _ (labels w c j k).2)
  intro p t pt f
  simp only [hz]
  exact transport w o a b s ns rep p t pt f
end AxisThree53

import Check119.F51CubeVertices
import Check119.F51Ambient
import Check119.P50Setup
import Check119.P50Shared
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000
namespace F51Grid
open P50 F51 Module Submodule Finset
noncomputable section

abbrev Data := Fin 3 → Dom
def left (u : Data) (a : Fin 5) (j : Fin 3) := (u j).1 a
def right (u : Data) (a : Fin 5) (j : Fin 3) := (u j).2 a

def gap (p : P50.Perm 4) : Dom →ₗ[ℝ] Coef 4 where
  toFun z i := z.1 i-z.2 (p i)
  map_add' x y := by ext;simp;ring
  map_smul' t x := by ext;simp;ring

theorem gap_ker (p : P50.Perm 4) : LinearMap.ker (gap p) = L p := by
  ext z
  rw [LinearMap.mem_ker,graph,funext_iff]
  simp [gap,sub_eq_zero]

variable {d : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} {X Y : Side 4 d}
  {σ : I → P50.Perm 4} {u : Data}

theorem dim_four (c : Case v X Y σ) (r : dim X Y=5) :
    finrank ℝ (K X Y) = 4 := by have := dimK X Y c.cx;omega

theorem inside (sp : base ⊔ span ℝ (Set.range u) = K X Y) (k) : u k ∈ K X Y :=
  sp ▸ (show u k ∈ base ⊔ span ℝ (Set.range u) from
    (le_sup_right : span ℝ (Set.range u) ≤ base ⊔ _) (subset_span (Set.mem_range_self _)))

theorem distinct (c : Case v X Y σ) (r : dim X Y=5)
    (no : ∀ g : P50.Perm 4, P50.rank X Y g≠1)
    (sp : base ⊔ span ℝ (Set.range u) = K X Y) : ¬Same (left u) (right u) := by
  rintro ⟨p,h⟩
  have inc : K X Y ≤ L p := by
    rw [←sp]
    apply sup_le (base_L p)
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (graph p _).mpr (fun j => congrFun (h j) k)
  have t := intersect X Y p
  rw [inf_eq_left.mpr inc,dim_four c r] at t
  exact no p (by omega)

theorem parallel (c : Case v X Y σ) (r : dim X Y=5)
    (no : ∀ g : P50.Perm 4, P50.rank X Y g≠1)
    (sp : base ⊔ span ℝ (Set.range u) = K X Y) (p : P50.Perm 4)
    (two : P50.rank X Y p=2) :
    ∃ w : F51Cube.Point, w ≠ 0 ∧ F51Cube.Parallel (left u) (right u) p w := by
  have t := intersect X Y p
  have q := slice (K X Y) (gap p)
  rw [gap_ker,dim_four c r] at q
  let Z := (K X Y).map (gap p)
  have hZ : finrank ℝ Z=1 := by unfold Z;omega
  obtain ⟨z,hz⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank ℝ Z by omega)
  have nz : z.val ≠ 0 := fun e => hz (Subtype.ext e)
  have le : span ℝ {z.val} ≤ Z := (span_singleton_le_iff_mem _ _).mpr z.property
  have eq := eq_of_le_of_finrank_eq le ((finrank_span_singleton nz).trans hZ.symm)
  have e (k) : ∃ t : ℝ, t • z.val = gap p (u k) := by
    apply mem_span_singleton.mp
    rw [eq]
    exact ⟨_,inside sp k,rfl⟩
  choose w hw using e
  have calc' (k i) : w k * z.val i = left u i k - right u (p i) k := congrFun (hw k) i
  refine ⟨w,?_,fun i => ⟨z.val i,funext fun k => ?_⟩⟩
  · intro zero
    apply distinct c r no sp
    refine ⟨p,fun i => funext fun k => sub_eq_zero.mp ?_⟩
    rw [←calc',zero,Pi.zero_apply,zero_mul]
  change left u i k - right u (p i) k = z.val i * w k
  rw [←calc',mul_comm]

end
end F51Grid
#print axioms F51Grid.gap_ker
#print axioms F51Grid.dim_four
#print axioms F51Grid.inside
#print axioms F51Grid.distinct
#print axioms F51Grid.parallel

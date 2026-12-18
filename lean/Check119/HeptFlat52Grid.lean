import Check119.HeptFlat52Fibre
import Check119.F51CubeGrid
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
namespace HeptFlat52
open Hept52 P50 Module Submodule Finset
noncomputable section
open scoped Classical
open HexFlat52 (Part Aligned glue cardinal)
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}


variable {J H D : Hept52.Sub} {i j : Fin 7}

def left (A : Hept52.Sub) (i : Fin 7) (x : A) : ℝ := x.val.1 i
def right (A : Hept52.Sub) (j : Fin 7) (x : A) : ℝ := x.val.2 j

theorem match_iff {s : Perm 6} : H ≤ L s ↔ ∀ i,left H i=right H (s i) := by
  constructor
  · exact fun le i => funext fun x => (graph _ _).mp (le x.property) i
  exact fun h x hx => (graph s x).mpr fun i => congrFun (h i) ⟨x,hx⟩

theorem submatch (h : left H i=right H j) (dh : D ≤ H) : left D i=right D j :=
  funext fun x => congrFun h ⟨x.val,dh x.property⟩

theorem joinmatch (j1 : left J i=right J j) (j2 : left D i=right D j) (e : J ⊔ D=H) :
    left H i=right H j := by
  funext x
  obtain ⟨y,m,z,n,r⟩ := mem_sup.mp (show x.val ∈ J ⊔ D by rw [e];exact x.property)
  change x.val.1 i=x.val.2 j
  rw [←r]
  exact congrArg₂ (· + ·) (congrFun j1 ⟨y,m⟩) (congrFun j2 ⟨z,n⟩)

theorem gridmatch (u : Fin 3 → Pair 6) (eq : ∀ k,(u k).1 i=(u k).2 j) :
    left (span ℝ (Set.range u)) i=right (span ℝ (Set.range u)) j := by
  funext x
  change x.val.1 i=x.val.2 j
  have h (z : Pair 6) (hz : z ∈ span ℝ (Set.range u)) : z.1 i=z.2 j := by
    induction hz using Submodule.span_induction with
    | mem z h => obtain ⟨k,rfl⟩ := h;exact eq k
    | zero => rfl
    | add x y _ _ a b => exact congrArg₂ (· + ·) a b
    | smul a x _ e => exact congrArg (a * ·) e
  exact h _ x.property

theorem small_block (u : Fin 3 → Pair 6) (g : Fin 3 → Perm 6) (sp : J ⊔ span ℝ (Set.range u)=H)
    (jg : ∀ i,J ≤ L (g i)) (axes : ∀ i j,j≠i → u j ∈ L (g i))
    (z : J → ℝ) (size : Fintype.card (Part (left J) z) ≤ 3) :
    Aligned (fun i : Part (left J) z => left H i.val) (fun i : Part (right J) z => right H i.val) := by
  let e (k) : Part (left J) z ≃ Part (right J) z :=
    Equiv.subtypeEquiv (g k) (fun i => by rw [match_iff.mp (jg k) i])
  let n := Fintype.card (Part (left J) z)
  let a : Fin n ≃ Part (left J) z := (Fintype.equivFin _).symm
  let b : Fin n ≃ Part (right J) z := a.trans (e 0)
  let X : F51Cube.Cloud n := fun i c => (u c).1 (a i).val
  let Y : F51Cube.Cloud n := fun i c => (u c).2 (b i).val
  have grid : F51Cube.Grid X Y := by
    intro k
    refine ⟨a.trans ((e k).trans b.symm),fun i j neq => ?_⟩
    simp only [X,Y,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact (graph _ _).mp (axes k j neq) _
  obtain ⟨p,hp⟩ := grid.small size
  let t := a.symm.trans (p.trans b)
  refine ⟨t,fun i => joinmatch (i.property.trans (t i).property.symm) (gridmatch u ?_) sp⟩
  intro k
  have h := congrFun (hp (a.symm i)) k
  simpa only [X,Y,Equiv.apply_symm_apply,t,Equiv.trans_apply] using h

end
end HeptFlat52
#print axioms HeptFlat52.match_iff
#print axioms HeptFlat52.submatch
#print axioms HeptFlat52.joinmatch
#print axioms HeptFlat52.gridmatch
#print axioms HeptFlat52.small_block

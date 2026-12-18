import Check119.TriSystem
namespace Tri119
open TriGeneric119 Finset
variable {I : Type} {d : ℕ}
def basis (m : ℕ) (k : Fin d) : ℝ := if k.val = m then 1 else 0

theorem test {X : Type} [AddCommMonoid X] [Module ℝ X] (x : Fin d → X) (k : Fin d) :
    (∑ t, basis k.val t • x t) = x k := by
  simp [basis,←Fin.ext_iff,ite_smul]

theorem enumerate (s : Finset I) : ∃ f : I → ℕ, ∀ k < s.card, ∃ i ∈ s, f i = k := by
  classical
  let e := Fintype.equivFin ↥s
  refine ⟨fun i => if h : i ∈ s then (e ⟨i,h⟩).val else 0,fun k hk => ?_⟩
  let i := e.symm ⟨k,by simpa using hk⟩
  exact ⟨i.val,i.property,by simp [i]⟩

def Spark (v : Table I d) :=
  ∀ s : Finset I, d ≤ s.card → ∀ x : Fin d → ℝ, (∀ i ∈ s, proj v x i = 0) → ∀ k,x k=0

theorem spark [Fintype I] : Typical {v : Table I d | Spark v} := by
  classical
  apply all_typical
  intro s
  by_cases l : d ≤ s.card
  · let L : I → Unit → ℝ →ₗ[ℝ] ℝ := fun i _ => if i ∈ s then LinearMap.id else 0
    obtain ⟨f,hf⟩ := enumerate s
    refine (transfer (d:=d) L ⟨fun i => basis (f i),?_⟩).mono ?_
    · intro x h k
      obtain ⟨i,hi,e⟩ := hf k (k.isLt.trans_le l)
      simpa only [L,if_pos hi,e,test,LinearMap.id_apply] using h i ()
    · intro v hv _ x h
      exact hv x (fun i _ => by by_cases a : i ∈ s <;> simp [L,a,h])
  · exact Typical.univ.mono (fun _ _ a => False.elim (l a))

def line (a : Hue) : E →ₗ[ℝ] ℝ where
  toFun x := at3 x a
  map_add' x y := by fin_cases a <;> simp +decide [at3];ring
  map_smul' c x := by fin_cases a <;> simp +decide [at3];ring

def diff (g : Color) : V →ₗ[ℝ] E where
  toFun := delta g
  map_add' x y := by
    funext k
    change x false k + y false k - line _ (x true + y true) = _ - line _ (x true) + (_ - line _ (y true))
    rw [map_add];ring
  map_smul' c x := by
    funext k
    change c * x false k - line _ (c • x true) = c * (x false k - line _ (x true))
    rw [map_smul,smul_eq_mul];ring

theorem plane_iff (g : Color) (x : V) : plane g x ↔ diff g x = 0 := by
  change _ ↔ delta g x = 0
  constructor
  · intro h;funext b;cases b
    · exact sub_eq_zero.mpr (h 0)
    · exact sub_eq_zero.mpr (h 1)
  · intro h i
    apply sub_eq_zero.mp
    rw [←at_delta,h];simp [at3]

theorem proj_map {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    (v : Table I d) (x : Fin d → X) (i : I) (f : X →ₗ[ℝ] Y) :
    f (proj v x i) = proj v (fun k => f (x k)) i := by simp [proj,map_sum]
end Tri119
#print axioms Tri119.spark
#print axioms Tri119.plane_iff

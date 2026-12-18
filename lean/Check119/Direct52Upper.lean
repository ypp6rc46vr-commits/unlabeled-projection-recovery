import Check119.Direct52Link
set_option maxHeartbeats 1200000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}
variable {I : Type} {n : ℕ} {v : I × Fin d → ℝ} {X Y : Fin n → Vec d}
  {g : Fin q → Equiv.Perm (Fin n)}

open DirectBox52

theorem Config.structure_bound (c : Config v X Y g) (hq : 3 ≤ q) (hn : 0<n)
    (lt : 2*n<2^(q+1)) :
    2*n+2=2^(q+1) ∧ Function.Injective X ∧ Function.Injective Y ∧
    (∀ [Fintype I],AlgebraicIndependent ℚ v → Fintype.card I ≤ q*(d-1)+1) := by
  letI : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  obtain ⟨α,t,e,x,y,w⟩ := c.grid hn
  letI : Fintype α := t
  have pos : ∃ z,weight x y z≠0 := by
    let i : Fin n := ⟨0,hn⟩
    refine ⟨x i,?_⟩
    have := w.norm c (x i)
    have := hit x i
    omega
  obtain ⟨m,u,o,a,b,s,sign,_,eq,tr⟩ := classify (weight x y) pos w.zero (w.many c hn)
    (by rw [w.mass_eq c,Fintype.card_fin];exact lt)
  rw [w.mass_eq c,Fintype.card_fin] at m
  obtain ⟨ix,iy⟩ := w.distinct c u
  refine ⟨m,ix,iy,?_⟩
  intro inst alg
  have hd : 2 ≤ d := by
    have r := finrank_le (⨆ j,plane X Y (g j) : Space d)
    rw [c.full] at r
    simp [Vec] at r
    omega
  exact w.bound c hq hd alg s sign eq tr

theorem upper [Fintype I] (hq : 3 ≤ q) (alg : AlgebraicIndependent ℚ v)
    (h : Admits q v) : Fintype.card I ≤ q*(d-1)+1 := by
  obtain ⟨n,hn,lt,X,Y,g,c⟩ := h
  exact (c.structure_bound hq hn lt).2.2.2 alg
end Direct52

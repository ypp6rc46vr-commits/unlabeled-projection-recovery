import Check119.Q122CubeRow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace Cube122
noncomputable section
open Finset Equiv Module
abbrev S := Fin 4
variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
variable {X Y : S → E} {u v w : E} {s t r : Perm S}
def Match (X Y : S → E) (s : Perm S) (u : E) :=
  ∀ i,∃ a : ℝ,a≠0 ∧ Y (s i)-X i=a • u

def Different (u v : E) := ∀ a : ℝ,u ≠ a • v

theorem noShared (su : Match X Y s u) (tv : Match X Y t v) (d : Different u v)
    (i : S) : s i ≠ t i := by
  intro h
  obtain ⟨a,ha,e⟩ := su i
  obtain ⟨b,_,f⟩ := tv i
  rw [h,f] at e
  exact d (a⁻¹*b) (by rw [mul_smul,e,inv_smul_smul₀ ha])

theorem Match.hold (su : Match X Y s u) (f : E →ₗ[ℝ] ℝ) (h : f u=0)
    (i : S) : f (Y (s i))=f (X i) := by
  obtain ⟨a,_,e⟩ := su i
  exact sub_eq_zero.mp (by rw [←map_sub,e,map_smul,h,smul_zero])

theorem zeroAll (su : Match X Y s u) (tv : Match X Y t v) (rw₀ : Match X Y r w)
    (d : Different u v) (e : Different u w) (g : Different v w)
    (cx : ∑ i,X i=0) (f : E →ₗ[ℝ] ℝ) (hu : f u=0) (hv : f v=0) (hw : f w=0) :
    (∀ i,f (X i)=0) ∧ ∀ i,f (Y i)=0 := by
  let A := fun i => ({s i,t i,r i} : Finset S)
  have card (i) : (A i).card=3 := by
    simp [A,noShared su tv d i,noShared su rw₀ e i,noShared tv rw₀ g i]
  have eq (i j) (h : j ∈ A i) : f (Y j)=f (X i) := by
    simp only [A,mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · rw [h,su.hold f hu]
    · rw [h,tv.hold f hv]
    rw [h,rw₀.hold f hw]
  have const (i j) : f (X i)=f (X j) := by
    have h := card_union_add_card_inter (A i) (A j)
    have l := card_le_univ (A i ∪ A j)
    rw [card,card] at h
    rw [Fintype.card_fin] at l
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (A i ∩ A j).card by omega)
    exact (eq i k (mem_inter.mp hk).1).symm.trans (eq j k (mem_inter.mp hk).2)
  have x (i) : f (X i)=0 := by
    have u : (∑ j,f (X j)) = ∑ _j : S,f (X i) := sum_congr rfl (fun j _ => const j i)
    rw [←map_sum,cx,map_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    norm_num at u
    linarith
  refine ⟨x,fun i => ?_⟩
  simpa using (su.hold f hu (s.symm i)).trans (x _)

def axesMap (L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v w : E) : E →ₗ[ℝ] Fin 3 → ℝ where
  toFun z j := L z (![u,v,w] j)
  map_add' _ _ := by ext;simp
  map_smul' _ _ := by ext;simp

theorem axesOfOnto {L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (h : Function.Surjective (axesMap L u v w)) :
    Axes u v w := by
  intro a b c eq
  have all (x y z : ℝ) : a*x+b*y+c*z=0 := by
    obtain ⟨p,t⟩ := h ![x,y,z]
    have t₀ : L p u=x := congrFun t 0
    have t₁ : L p v=y := congrFun t 1
    have t₂ : L p w=z := congrFun t 2
    simpa only [map_add,map_smul,smul_eq_mul,t₀,t₁,t₂,map_zero] using congrArg (L p) eq
  exact ⟨by simpa using all 1 0 0,by simpa using all 0 1 0,by simpa using all 0 0 1⟩

theorem independent [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (F : E →ₗ[ℝ] W)
    (rk : 3 ≤ finrank ℝ (LinearMap.range F))
    (ker : ∀ z,(∀ i,L z (X i)=0) → (∀ i,L z (Y i)=0) → F z=0)
    (su : Match X Y s u) (tv : Match X Y t v) (rw₀ : Match X Y r w)
    (d : Different u v) (e : Different u w) (g : Different v w) (cx : ∑ i,X i=0) :
    Axes u v w := by
  let G := axesMap L u v w
  have sub : LinearMap.ker G ≤ LinearMap.ker F := by
    intro z hz
    change G z=0 at hz
    have t := zeroAll su tv rw₀ d e g cx (L z) (congrFun hz 0) (congrFun hz 1) (congrFun hz 2)
    exact ker z t.1 t.2
  have q := Submodule.finrank_mono sub
  have l := LinearMap.finrank_range_add_finrank_ker G
  have m := LinearMap.finrank_range_add_finrank_ker F
  apply axesOfOnto (L:=L)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change finrank ℝ (LinearMap.range G)=_
  have y := Submodule.finrank_le (LinearMap.range G)
  simp at y ⊢
  omega
end
end Cube122
#print axioms Cube122.zeroAll
#print axioms Cube122.independent

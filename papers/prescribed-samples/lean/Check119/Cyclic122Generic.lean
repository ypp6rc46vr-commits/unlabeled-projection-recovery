import Check119.Cyclic122Center
import Check119.Cyclic122Extend
noncomputable section
namespace Cyclic122
open Polynomial Finset MeasureTheory
open scoped Classical
variable {I : Type} [Fintype I] {x : I → ℝ} {T G : Finset ℝ}
def base (T : Finset ℝ) := IntermediateField.adjoin ℚ (Set.range (fun t : ↥T => t.val))
def hold (T : Finset ℝ) : Family := LinearMap.ker (M122Jac.effects (fun t : ↥T => t.val))
def nodes (x : I → ℝ) : Finset ℝ := univ.image x

theorem free_of_independent {K : Type} [Field K] [Algebra K ℝ]
    (h : AlgebraicIndependent K x) : Free ⊤ (nodes x) := by
  intro f
  obtain ⟨a,_,k⟩ := Slope50.prescribed h (fun i => f (x i))
  refine ⟨⟨a,Submodule.mem_top⟩,?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact k i

theorem preset_of_independent (h : AlgebraicIndependent (base T) x) :
    Preset (hold T) (T ∪ nodes x) (nodes x) ∧ Disjoint T (nodes x) ∧
     (nodes x).card = Fintype.card I := by
  have fix (b : hold T) (y : ℝ) (hy : y ∈ T) : b.val y=0 := congrFun b.property ⟨y,hy⟩
  have free : Free (hold T) (nodes x) := by
    intro f
    obtain ⟨a,u,k⟩ := Slope50.prescribed h (fun i => f (x i))
    refine ⟨⟨a,?_⟩,?_⟩
    · change M122Jac.effects (fun t : ↥T => t.val) a = 0
      exact funext fun t => u ⟨t.val,IntermediateField.subset_adjoin _ _ (Set.mem_range_self t)⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact k i
  refine ⟨⟨subset_union_right,free,fun y hy z b => fix b y ((mem_union.mp hy).resolve_right z)⟩,
    disjoint_left.mpr ?_,by rw [nodes,card_image_of_injective _ h.injective,card_univ]⟩
  intro y hy k
  obtain ⟨a,e⟩ := free (fun _ => 1)
  exact zero_ne_one ((fix a y hy).symm.trans (e y k))

theorem ae_generic (T : Finset ℝ) (I : Type) [Fintype I] :
    ∀ᵐ x : I → ℝ ∂volume,AlgebraicIndependent (base T) x := by
  letI : Countable (base T) := Slope50.small (fun t : ↥T => t.val)
  exact Slope50.ae_independent _ _

theorem covered_rank {l : ℕ} (h : Covered l T) {A : Family}
    (f : Free A G) (sub : G ⊆ T) : G.card ≤ 2*l+1 := by
  obtain ⟨p,q,a,b,c,e⟩ := h
  have t : Preset A G G := ⟨Subset.rfl,f,fun _ u v => (v u).elim⟩
  rcases hits t a b c (fun y hy => e y (sub hy)) with z|z <;> omega

theorem packed_rank {D : ℕ} {P : Pol} (h : Packed D P) {A : Family}
    (f : Free A G) (z : ∀ x ∈ G,eval x P=0) : G.card ≤ 2*D+2 := by
  obtain ⟨l,s,d,p,q,u,v,dp,dq,du,dv,n,e⟩ := h
  let U := G.filter (fun x => eval x (four p q)=0)
  have a : Covered l U := ⟨p,q,dp,dq,(mul_ne_zero_iff.mp n).1,fun _ h => (mem_filter.mp h).2⟩
  have b : Covered s (G \ U) := by
    refine ⟨u,v,du,dv,(mul_ne_zero_iff.mp n).2,?_⟩
    intro x hx
    obtain ⟨g,k⟩ := mem_sdiff.mp hx
    have w : eval x (four p q * four u v)=0 := by rw [e,eval_neg,eval_mul,z x g,mul_zero,neg_zero]
    rw [eval_mul] at w
    exact (mul_eq_zero.mp w).resolve_left (fun r => k (mem_filter.mpr ⟨g,r⟩))
  have part (S : Finset ℝ) (i : S ⊆ G) : Free A S := by
    intro g
    obtain ⟨w,v⟩ := f g
    exact ⟨w,fun y h => v y (i h)⟩
  have sub : U ⊆ G := filter_subset ..
  have m := covered_rank a (part _ sub) Subset.rfl
  have r := covered_rank b (part _ sdiff_subset) Subset.rfl
  rw [card_sdiff_of_subset sub] at r
  omega
end Cyclic122
#print axioms Cyclic122.free_of_independent
#print axioms Cyclic122.preset_of_independent
#print axioms Cyclic122.ae_generic
#print axioms Cyclic122.covered_rank
#print axioms Cyclic122.packed_rank

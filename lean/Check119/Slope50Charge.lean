import Check119.Slope50Rows
noncomputable section
namespace Slope50
open Module Submodule P50
variable {I J : Type} [Fintype J] {d : ℕ}
def residual (x : J → Vec d) :
    D →ₗ[ℝ] LinearMap.ker (frame x) →ₗ[ℝ] LinearMap.range (frame x) where
  toFun a := (moving x a).restrict (fun _ h => stays x a h)
  map_add' a b := by ext c; change moving x (a+b) c.val _ = _; rw [map_add];rfl
  map_smul' r a := by ext c; change moving x (r • a) c.val _ = _; rw [map_smul];rfl

theorem factor (x : J → Vec d) (a : D) (h : residual x a = 0)
    (p : Vec d →ₗ[ℝ] (J → ℝ)) (hp : ∀ u,frame x (p (frame x u)) = frame x u)
    (y : Vec d) (hy : y ∈ span ℚ (Set.range x)) :
    delta a y = moving x a (p y) := by
  classical
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    have eq : frame x (Pi.single j 1 - p (x j)) = 0 := by
      have w := hp (Pi.single j 1)
      unfold frame at *
      simp only [Fintype.linearCombination_apply_single,one_smul] at w
      rw [map_sub,Fintype.linearCombination_apply_single,one_smul,w,sub_self]
    let b : LinearMap.ker (frame x) := ⟨Pi.single j 1 - p (x j),eq⟩
    have q := congrArg Subtype.val (DFunLike.congr_fun h b)
    have z : moving x a (Pi.single j 1 - p (x j)) = 0 := q
    rw [map_sub,sub_eq_zero] at z
    exact (show delta a (x j) = moving x a (Pi.single j 1) by
      change _ = Fintype.linearCombination ℝ _ _
      rw [Fintype.linearCombination_apply_single,one_smul];rfl).trans z
  | zero => simp [delta,funext_iff]
  | add u v _ _ hu hv =>
    rw [map_add,map_add,←hu,←hv]
    ext;simp [delta]
  | smul r u _ hu =>
    rw [map_rat_smul,map_rat_smul,←hu]
    ext;simp only [delta,Pi.smul_apply,map_rat_smul]

theorem silent (a : D) (v : Vec d) (L : Vec d →ₗ[ℝ] Vec d) (A : Set (Vec d))
    (z : ∀ x ∈ A, x ⬝ᵥ v = 0) (e : ∀ x ∈ A,delta a x = L x)
    (x : Vec d) (hx : x ∈ span ℝ A) (kill : L x = 0) :
    dot (delta a v) x = 0 := by
  let f := ((dot v).comp L) + dot (delta a v)
  have inc : span ℝ A ≤ LinearMap.ker f := by
    apply span_le.mpr
    intro y hy
    change dot v (L y) + dot (delta a v) y = 0
    rw [←e y hy]
    exact (congrArg (· + dot (delta a v) y) (dotProduct_comm v (delta a y))).trans
      (zero a y v (z y hy))
  have k : dot v (L x) + dot (delta a v) x = 0 := inc hx
  rwa [kill,map_zero,zero_add] at k
end Slope50
#print axioms Slope50.factor
#print axioms Slope50.silent

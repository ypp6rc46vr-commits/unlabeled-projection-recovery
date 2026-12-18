import Check119.Slope50Compact
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
namespace Slope50
open P50 Filter Topology
variable {n s : ℕ}
def bent (f : Module.Dual ℚ ℝ) (t : ℝ) : ℝ →+ ℝ where
  toFun x := x + t * (f x : ℝ)
  map_zero' := by simp
  map_add' x y := by rw [map_add,Rat.cast_add];ring

theorem nearby (f : Module.Dual ℚ ℝ) (u x y : ℝ) (e : x ≤ y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,bent f (t*u) x ≤ bent f (t*u) y := by
  rcases e.eq_or_lt with rfl|h
  · simp
  have a : Continuous (fun t : ℝ => x + t*u*(f x : ℝ)) := by fun_prop
  have b : Continuous (fun t : ℝ => y + t*u*(f y : ℝ)) := by fun_prop
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact (a.continuousAt.eventually_lt b.continuousAt (by simpa using h :
    x + (0:ℝ)*u*(f x : ℝ) < y + (0:ℝ)*u*(f y : ℝ))).mono fun _ k => k.le

theorem remain {P : Profile n s} {w : Perm s → ℝ} (h : Valid P w)
    (f : Module.Dual ℚ ℝ) (z : f 1=0) (u : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,Valid P (bent f (t*u) ∘ w) := by
  let A := Set.range (table P)
  have h' : w ∈ poly A := (valid _ _).mp h
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ g,0 ≤ bent f (t*u) (w g) := by
    apply eventually_all.mpr
    intro g
    simpa only [map_zero] using nearby f u 0 _ (h.1 g)
  have b : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ j ∈ A,sat (bent f (t*u) ∘ w) j := by
    apply (Set.toFinite A).eventually_all.mpr
    intro j hj
    apply (nearby f u _ _ (h'.2 j hj)).mono
    intro t e
    let p := bent f (t*u)
    have one : p 1=1 := by simp [p,bent,z]
    have act (x : ℝ) (k : ℕ) : p (x*k) = p x*k := by
      rw [mul_comm,mul_comm (p x),←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul]
    have nat (k : ℕ) : p k = k := by simpa [one] using act 1 k
    change p (∑ g,w g*(j.1 g).val) ≤ p (j.2.val:ℝ) at e
    simp only [map_sum,act,nat] at e
    exact e
  exact (a.and b).mono fun t ht => (valid _ _).mpr ht

theorem rational {y : ℝ} (hy : IsGreatest (scores n) y) : ∃ q : ℚ,(q:ℝ) = y := by
  let p := LinearMap.range (Algebra.linearMap ℚ ℝ)
  suffices k : y ∈ p by
    obtain ⟨q,h⟩ := k
    exact ⟨q,by simpa using h⟩
  by_contra bad
  obtain ⟨f,nz,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  have z : f 1=0 := by
    have t : f 1 ∈ p.map f := ⟨1,⟨1,by simp⟩,rfl⟩
    rw [k] at t;exact t
  obtain ⟨s,P,w,h,e⟩ := hy.1
  let u : ℝ := f y
  have ne : u ≠ 0 := by unfold u;exact_mod_cast nz
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,ok⟩ := (pos.and (remain h f z u)).exists
  have le := hy.2 (show bent f (t*u) y ∈ scores n from
    ⟨s,P,_,ok,by conv_lhs => rw [e,map_sum]
                 rfl⟩)
  change y + t*u*u ≤ y at le
  have wpos : 0<t*u*u := by rw [mul_assoc];exact mul_pos ht (mul_self_pos.mpr ne)
  linarith
end Slope50
#print axioms Slope50.remain
#print axioms Slope50.rational

import Check119.Q122Cube
namespace Rect122
noncomputable section
open Cube122 Module Equiv
variable {d : ℕ} {X Y : S → Space d} {s t : Perm S} {u v : Space d}

def probe (u v : Space d) : Space d →ₗ[ℝ] Fin 2 → ℝ where
  toFun z j := pairing d z (![u,v] j)
  map_add' _ _ := by ext;simp
  map_smul' _ _ := by ext;simp

theorem varied (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ i,X i=0) (su : Match X Y s u) (_tv : Match X Y t v) :
    ∃ (z : Space d) (a : S),pairing d z u=0 ∧ pairing d z v=0 ∧
      pairing d z (X a)≠pairing d z (X 0) := by
  by_contra! h
  let G := probe u v
  have sub : LinearMap.ker G ≤ LinearMap.ker (pairMap X Y) := by
    intro z hz
    change G z=0 at hz
    let f := pairing d z
    have hu : f u=0 := congrFun hz 0
    have hv : f v=0 := congrFun hz 1
    have const (i) : f (X i)=f (X 0) := h z i hu hv
    have q : (∑ i,f (X i))=∑ _i : S,f (X 0) := Finset.sum_congr rfl (fun i _ => const i)
    rw [←map_sum,cx,map_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at q
    norm_num at q
    have eq (i) : f (X i)=0 := (const i).trans (by linarith)
    have y (i) : f (Y i)=0 := by simpa using (su.hold f hu (s.symm i)).trans (eq _)
    exact Prod.ext (funext eq) (funext y)
  have e := Submodule.finrank_mono sub
  have l := LinearMap.finrank_range_add_finrank_ker G
  have m := LinearMap.finrank_range_add_finrank_ker (pairMap X Y)
  have y := Submodule.finrank_le (LinearMap.range G)
  simp at y
  linarith! only [e,l,m,y,rk]

def swap : Perm S :=
  Equiv.swap 0 1 * Equiv.swap 2 3

theorem arrange {τ : Perm S} (hf : ∀ i, τ i ≠ i) (g : S → ℝ) (inv : ∀ i,g (τ i)=g i)
    {a : S} (h : g a ≠ g 0) :
    ∃ p : Perm S,∀ j,τ (p j)=p (swap j) := by
  have a0 : a≠0 := by rintro rfl;contradiction
  have a1 : a≠τ 0 := by intro e;rw [e,inv] at h;contradiction
  have a2 : τ a≠0 := by intro e;exact h ((inv a).symm.trans (congrArg g e))
  have a3 := τ.injective.ne a0
  let p : S → S := ![0,τ 0,a,τ a]
  have inj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p,hf,Ne.symm (hf 0),Ne.symm (hf a),a0,a1,a2,a3,
        Ne.symm a0,Ne.symm a1,Ne.symm a2,Ne.symm a3]
  have bij := (Finite.injective_iff_bijective).mp inj
  have z : τ (τ 0)=0 := by
    obtain ⟨j,e⟩ := bij.2 (τ (τ 0))
    have t : g (p j)=g 0 := by rw [e,inv,inv]
    have n : p j≠τ 0 := by rw [e];exact hf _
    fin_cases j
    · exact e.symm
    · exact False.elim (n rfl)
    · exact False.elim (h t)
    exact False.elim (h ((inv a).symm.trans t))
  have q : τ (τ a)=a := by
    obtain ⟨j,e⟩ := bij.2 (τ (τ a))
    have t : g (p j)=g a := by rw [e,inv,inv]
    have n : p j≠τ a := by rw [e];exact hf _
    fin_cases j
    · exact False.elim (h t.symm)
    · exact False.elim (h (t.symm.trans (inv 0)))
    · exact e.symm
    exact False.elim (n rfl)
  refine ⟨Equiv.ofBijective p bij,?_⟩
  intro j
  fin_cases j
  · exact rfl
  · exact z
  · exact rfl
  exact q
end
end Rect122
#print axioms Rect122.varied
#print axioms Rect122.arrange

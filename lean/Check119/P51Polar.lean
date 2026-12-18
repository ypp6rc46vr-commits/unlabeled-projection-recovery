import Check119.P51Pf
namespace P51
open Module Submodule
noncomputable section

def bil : Alt →ₗ[ℝ] Dual ℝ Alt where
  toFun x :=
    { toFun := polar x
      map_add' := by intros; simp [polar,pf]; ring
      map_smul' := by intros; simp [polar,pf]; ring }
  map_add' x y := by ext z; simp [polar,pf];ring
  map_smul' a x := by ext z; simp [polar,pf];ring

theorem nondegenerate : Function.Injective bil := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x e
  funext i
  have h : polar x (Pi.single ((5 : Fin 6)-i) 1) = 0 :=
    DFunLike.congr_fun e _
  fin_cases i <;> simp +decide [polar,pf] at h ⊢ <;> linarith!

theorem isotropic (A : Submodule ℝ Alt) (h : ∀ x ∈ A,pf x = 0) : finrank ℝ A ≤ 3 := by
  let W := A.map bil
  have inc : A ≤ W.dualCoannihilator := by
    intro x hx
    apply (mem_dualCoannihilator _).mpr
    rintro _ ⟨y,hy,rfl⟩
    change polar y x=0
    rw [polar,h _ (A.add_mem hy hx),h y hy,h x hx];ring
  have r := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have s : finrank ℝ A = finrank ℝ W :=
    (Submodule.equivMapOfInjective _ nondegenerate A).finrank_eq
  have t := Submodule.finrank_mono inc
  rw [finrank_pi,Fintype.card_fin] at r
  omega

abbrev Space := Alt × ℝ
def proj := LinearMap.fst ℝ Alt ℝ

theorem witness (A : Submodule ℝ Space)
    (h : 5 ≤ finrank ℝ A ∨ (4 ≤ finrank ℝ A ∧ ∀ x ∈ A,proj x=0 → x=0)) :
    ∃ x ∈ A,pf x.1 ≠ 0 := by
  by_contra! b
  have small := isotropic (A.map proj) (by rintro _ ⟨x,hx,rfl⟩;exact b x hx)
  have e := P50.slice A proj
  rcases h with t|⟨t,f⟩
  · have z := proj.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (fun y => ⟨(y,0),rfl⟩),finrank_top,finrank_prod,finrank_self] at z
    have u : finrank ℝ (LinearMap.ker proj) = 1 := by omega
    have k := Submodule.finrank_mono (show (A ⊓ LinearMap.ker proj : Submodule ℝ Space) ≤ _ from inf_le_right)
    have ku := k.trans_eq u
    omega
  have k : A ⊓ LinearMap.ker proj = ⊥ := eq_bot_iff.mpr (fun x hx => f x hx.1 hx.2)
  rw [k,finrank_bot] at e;omega
end
end P51

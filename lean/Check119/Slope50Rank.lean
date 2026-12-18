import Check119.Slope50Tilt
set_option synthInstance.maxSize 4096
noncomputable section
namespace Slope50
open Module Submodule P50
variable {I J : Type} [Fintype I] {r a : ℕ}

theorem retract (W : sub r) : ∃ p : Vec r →ₗ[ℝ] W, ∀ x ∈ W,p x = 0 → x = 0 := by
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  refine ⟨p,fun x hx e => ?_⟩
  have t : p x = ⟨x,hx⟩ := DFunLike.congr_fun hp ⟨x,hx⟩
  exact congrArg Subtype.val (t.symm.trans e)

theorem rank (u : I → Vec r) (t : Fin a → I → ℝ) (c : J → ℝ) (U : I → sub r)
    (free : Free (fun z : Fin a × I => t z.1 z.2) c)
    (fixed : ∀ b : freeze c,∀ i,delta b.val (u i) ∈ U i)
    (e : ∀ j,frame u (t j) = 0) :
    let H := LinearMap.range (frame u)
    let h := finrank ℝ H
    a*h ≤ h*(r-h)+∑ i,finrank ℝ (U i ⊓ H : sub r) := by
  intro H h
  obtain ⟨p,hp⟩ := pinv (frame u)
  choose f hf using fun i => retract (U i ⊓ H)
  let L := (tilt u p).domRestrict (freeze c)
  let G : freeze c →ₗ[ℝ] (∀ i, ↥(U i ⊓ H)) := LinearMap.pi fun i =>
    ((f i).comp (M122Jac.effects (u i))).domRestrict (freeze c)
  have k (b : freeze c) (z : (L.prod G) b = 0) : columns u t c b = 0 := by
    have first : tilt u p b.val = 0 := congrArg Prod.fst z
    have second : G b = 0 := congrArg Prod.snd z
    have gone : delta b.val ∘ u = 0 := funext fun i => hf i _
      ⟨fixed b i,stationary u p hp b.val first i⟩ (congrFun second i)
    funext j
    apply Subtype.ext
    have w := product u b.val (t j)
    have m : moving u b.val (t j) = 0 := by
      change frame (delta b.val ∘ u) (t j) = 0
      rw [gone]
      simp [frame,Fintype.linearCombination_apply]
    rw [e,m,zero_add,show delta b.val (0 : Vec r) = 0 by ext;simp [delta]] at w
    exact w.symm
  have le := bound (columns u t c) (L.prod G) (full_col u t c free) k
  have dim : finrank ℝ (Vec r ⧸ H) = r-h := by
    have m := H.finrank_quotient_add_finrank
    rw [show finrank ℝ (Vec r) = r by simp [Vec]] at m
    unfold h
    omega
  change finrank ℝ (Fin a → H) ≤ finrank ℝ ((H →ₗ[ℝ] Vec r ⧸ H) × (∀ i,↥(U i ⊓ H))) at le
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,finrank_prod,finrank_linearMap,dim,finrank_pi_fintype] at le
  exact le

theorem solve_rank (u : I → Vec r) (t : Fin a → I → ℝ) (c : J → ℝ) (U : I → sub r)
    (hr : r ≤ a)
    (pack : ∀ H : sub r,(∑ i,finrank ℝ (U i ⊓ H : sub r)) ≤ (a-r)*finrank ℝ H)
    (free : Free (fun z : Fin a × I => t z.1 z.2) c)
    (fixed : ∀ b : freeze c,∀ i,delta b.val (u i) ∈ U i)
    (e : ∀ j,frame u (t j) = 0) : ∀ i,u i=0 := by
  classical
  let H := LinearMap.range (frame u)
  let h := finrank ℝ H
  have d : h ≤ r := (H.finrank_le).trans_eq (by simp [Vec])
  have u1 := (rank u t c U free fixed e).trans (Nat.add_le_add_left (pack H) _)
  change a*h ≤ h*(r-h)+(a-r)*h at u1
  have z : h = 0 := by
    rw [Nat.mul_sub_left_distrib,Nat.sub_mul] at u1
    have s := Nat.mul_le_mul_left h d
    have q := Nat.mul_le_mul_right h hr
    rw [mul_comm h r] at u1 s
    have : h*h = 0 := by omega
    exact (Nat.mul_eq_zero.mp this).elim id id
  have bot := Submodule.finrank_eq_zero.mp z
  intro i
  have mem : u i ∈ H :=
    ⟨Pi.single i 1,by unfold frame; rw [Fintype.linearCombination_apply_single,one_smul]⟩
  rw [bot] at mem
  exact mem
end Slope50
#print axioms Slope50.rank
#print axioms Slope50.solve_rank

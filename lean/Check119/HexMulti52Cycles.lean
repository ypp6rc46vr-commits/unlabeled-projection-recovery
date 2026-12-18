import Check119.HexMulti52Dim
set_option maxHeartbeats 1000000
namespace Hex52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 5} {g h l : P50.Perm 5}


abbrev Plane (X Y : Side 5 d) (g h : P50.Perm 5) := line X Y g ⊔ line X Y h

theorem step_in (X Y : Side 5 d) (g : P50.Perm 5) (i : Fin 6) :
    X i - Y (g i) ∈ line X Y g :=
  subset_span (Set.mem_range_self (f:=diff X Y g) i)

theorem across (X Y : Side 5 d) (g h : P50.Perm 5) {i j : Fin 6}
    (same : idx (g⁻¹*h) i = idx (g⁻¹*h) j) : X i-X j ∈ Plane X Y g h := by
  obtain ⟨k,hk⟩ := (idx_fiber _ same).exists_nat_pow_eq
  rw [←hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    let u := (g⁻¹*h)^k
    let m := step_in X Y g ((g⁻¹*h) (u i))
    have m' := step_in X Y h (u i)
    rw [Equiv.Perm.mul_apply,g.apply_inv_self] at m
    rw [pow_succ',Equiv.Perm.mul_apply]
    have q := (Plane X Y g h).sub_mem (mem_sup_right m') (mem_sup_left m)
    rw [sub_sub_sub_cancel_right] at q
    simpa only [u,sub_add_sub_cancel] using (Plane X Y g h).add_mem ih q

theorem acrossY (X Y : Side 5 d) (g h : P50.Perm 5) {i j : Fin 6}
    (same : idx (g⁻¹*h) i = idx (g⁻¹*h) j) : X i-Y (g j) ∈ Plane X Y g h := by
  simpa only [sub_add_sub_cancel] using (Plane X Y g h).add_mem (across X Y g h same)
    (mem_sup_left (step_in X Y g j))

theorem smallPair (g h : P50.Perm 5) (dis : ∀ i,g i≠h i)
    (ev : sign (g⁻¹*h) ≠ -1) : Fintype.card (Idx (g⁻¹*h)) ≤ 2 := by
  obtain ⟨a,b⟩ := disjoint_formula g h dis
  rw [dim_joint] at a b
  rw [idx_card]
  by_contra! large
  have eq : (g⁻¹*h).cycleType.card + (fixes (g⁻¹*h)).card = 3 := by omega
  rw [eq] at b
  exact ev (b.trans (by decide))

theorem orders {R : Type} [Fintype R] (n : Fintype.card R ≤ 2)
    {a b c d : R} (ab : a≠b) (cd : c≠d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have each (u : R) : u=a ∨ u=b := by
    by_contra! z
    have t := card_le_univ ({u,a,b} : Finset R)
    simp [z.1,z.2,ab] at t
    omega
  rcases each c with e|e <;> rcases each d with f|f <;> grind

end
end Hex52.Case
#print axioms Hex52.Case.step_in
#print axioms Hex52.Case.across
#print axioms Hex52.Case.acrossY
#print axioms Hex52.Case.smallPair
#print axioms Hex52.Case.orders

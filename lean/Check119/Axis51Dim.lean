import Check119.Axis51Cycles
set_option maxHeartbeats 750000
namespace Axis51
noncomputable section
open P50 Finset Module
variable {A B C : Block} {I : Type} [Fintype I]

def add4 (A B C : Block) (g : P50.Perm 4) : (Fin 4 → ℝ) →ₗ[ℝ] F51.Dom :=
  (LinearMap.proj 0).smulRight F51.diag + (LinearMap.proj 1).smulRight (emb g (flag A)) +
  (LinearMap.proj 2).smulRight (emb g (flag B)) + (LinearMap.proj 3).smulRight (emb g (flag C))

theorem add4inj (g : P50.Perm 4) (a : A.card=2) (b : B.card=2) (c : C.card=2)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    Function.Injective (add4 A B C g) := by
  intro f k e
  have eq (i : Pt) : (f 0-k 0)+(f 1-k 1)*flag A i+(f 2-k 2)*flag B i+(f 3-k 3)*flag C i=0 := by
    have d := congrArg (fun z : F51.Dom => z.1 i) e
    simp [add4,LinearMap.smulRight_apply,emb,F51.diag] at d
    linarith
  obtain ⟨w,x,y,z⟩ := independent a b c ab ac bc _ _ _ _ eq
  funext i
  fin_cases i
  · exact sub_eq_zero.mp w
  · exact sub_eq_zero.mp x
  · exact sub_eq_zero.mp y
  · exact sub_eq_zero.mp z

theorem dim4 (g : P50.Perm 4) (a : A.card=2) (b : B.card=2) (c : C.card=2)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (M : F51.Sub)
    (t : F51.diag ∈ M) (x : emb g (flag A) ∈ M)
    (y : emb g (flag B) ∈ M) (z : emb g (flag C) ∈ M) : 4 ≤ F51.count M := by
  have le : LinearMap.range (add4 A B C g) ≤ M := by
    rintro _ ⟨f,rfl⟩
    exact M.add_mem (M.add_mem (M.add_mem (M.smul_mem (f 0) t) (M.smul_mem (f 1) x))
      (M.smul_mem (f 2) y)) (M.smul_mem (f 3) z)
  have k := F51.mono le
  rw [F51.count,LinearMap.finrank_range_of_inj (add4inj g a b c ab ac bc),finrank_pi,
    Fintype.card_fin] at k
  exact k

end
end Axis51
#print axioms Axis51.add4inj
#print axioms Axis51.dim4

import Check119.P50Cancel
import Check119.Q122CountSpark
namespace Flag50
open P50 Tri119 Q122Count Finset
variable {I : Type} {d n : ℕ}
def Recover (n : ℕ) (v : I × Fin d → ℝ) := ∀ X Y : Fin n → Fin d → ℝ,
    (∀ i,Same (fun a => proj v (X a) i) (fun a => proj v (Y a) i)) → Same X Y

def Match (v : I × Fin d → ℝ) (X Y : Fin n → Vec d) :=
    ∀ i,Same (fun a => proj v (X a) i) (fun a => proj v (Y a) i)

theorem reduce (v : I × Fin d → ℝ) (bad : ¬Recover n v) :
    ∃ s,s+1 ≤ n ∧ ∃ X Y : Side s d,Match v X Y ∧ ∀ a b,X a ≠ Y b := by
  induction n with
  | zero => exact (bad fun _ _ _ => ⟨Equiv.refl _,fun i => Fin.elim0 i⟩).elim
  | succ n ih =>
    unfold Recover at bad
    push Not at bad
    obtain ⟨X,Y,matchXY,ne⟩ := bad
    by_cases h : ∀ a b,X a≠Y b
    · exact ⟨n,le_rfl,X,Y,matchXY,h⟩
    push Not at h
    obtain ⟨a,b,e⟩ := h
    obtain ⟨s,le,z⟩ := ih (fun ok => ne ((cancel a b e).mpr (ok (tail a X) (tail b Y) fun i =>
      (cancel (X:=fun a => proj v (X a) i) (Y:=fun a => proj v (Y a) i) a b (by simp [e])).mp (matchXY i))))
    exact ⟨s,by omega,z⟩

structure Bad (v : I × Fin d → ℝ) (s : ℕ) where
  X : Side s d
  Y : Side s d
  σ : I → Perm s
  cx : ∑ a,X a = 0
  cy : ∑ a,Y a = 0
  off : ∀ a b,X a ≠ Y b
  agree : ∀ i a,proj v (X a) i = proj v (Y (σ i a)) i

variable [Fintype I] {v : I × Fin d → ℝ}

theorem prepare (alg : AlgebraicIndependent ℚ v) (m : d ≤ Fintype.card I) (bad : ¬Recover n v) :
    ∃ s,s+1 ≤ n ∧ Nonempty (Bad v s) := by
  obtain ⟨s,h,X,Y,mt,off⟩ := reduce v bad
  unfold Match Same at mt
  choose σ eq using mt
  dsimp only at eq
  have sum (Z : Side s d) (i : I) :
      proj v (∑ a, Z a) i = ∑ a, proj v (Z a) i := by
    simp only [proj,sum_apply,smul_sum]
    rw [sum_comm]
  have e : ∑ a,X a = ∑ a,Y a := by
    apply separate (spark_of_independent v alg) univ (by rw [card_univ];exact m)
    intro i _
    rw [sum,sum]
    exact Fintype.sum_equiv (σ i) _ _ (eq i)
  let c := ((↑(s+1):ℝ))⁻¹ • ∑ i,X i
  have cx : ∑ i,(X i-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,sub_eq_zero]
    unfold c
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  have cy : ∑ i,(Y i-c)=0 := by
    rw [sum_sub_distrib,←e,←sum_sub_distrib];exact cx
  refine ⟨s,h,⟨fun i => X i-c,fun i => Y i-c,σ,cx,cy,fun i j q => off i j (sub_left_inj.mp q),?_⟩⟩
  intro i a
  simp only [proj,Pi.sub_apply,smul_sub,sum_sub_distrib]
  exact congrArg (· - proj v c i) (eq i a)
end Flag50

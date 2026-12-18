import Check119.Split50Reduce
namespace Flag50
open Ent50
noncomputable section
variable {s d n : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ}

theorem twice (hn : 0 < n) : L (2*n) = L n + 1 := by
  have e : N (2*n) = 2*N n := by unfold N;push_cast;rfl
  unfold L
  rw [e,Real.logb_mul (by norm_num) (by unfold N;positivity),log_two,add_comm]

theorem rise (d : ℕ) (hn : 2 ≤ n) : cutoff d n + d ≤ cutoff d (2*n) := by
  have cm : C n ≤ C (2*n) := by
    unfold C
    exact_mod_cast Nat.pow_le_pow_left (show n-1 ≤ 2*n-1 by omega) 2
  have nm : N n ≤ N (2*n) := by unfold N;exact_mod_cast (show 2*n ≤ 2*(2*n) by omega)
  have bm : B n ≤ B (2*n) := by
    have h := size hn
    unfold B
    exact mul_le_mul nm (by linarith) (by linarith) (by linarith)
  have bp := bpos hn
  have cm' := cpos n
  have p : 1/(B n + 1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have z : 0 ≤ L n-1/(B n+1)+1 := by linarith [length hn]
  have a := one_div_le_one_div_of_le (by positivity : 0 < B n + 1) (add_le_add bm (le_refl 1))
  unfold cutoff
  rw [twice (by omega)]
  apply le_trans _ (mul_le_mul (add_le_add (le_refl (d:ℝ)) cm)
    (show L n - 1/(B n+1)+1 ≤ L n+1 - 1/(B (2*n)+1) by linarith) z
    (add_nonneg (Nat.cast_nonneg _) (cpos _)))
  linarith

theorem necessary {n : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} (hd : 2 ≤ d) (hn : 2 ≤ n) (alg : AlgebraicIndependent ℚ v)
    (many : cutoff d n < Fintype.card I) (bad : ¬ Recover n v) :
    ∃ j : ℕ,n=2^j ∧ Fintype.card I ≤ (j+1)*(d-1) := by
  obtain ⟨k,W,e,c,w,aw,bw⟩ := descend hd hn alg many bad
  by_cases t : k=1
  · subst k
    have l : Fintype.card W < d := lt_of_not_ge (fun h => bw (single aw h))
    refine ⟨1,by omega,?_⟩
    omega
  have hk : 2 ≤ k := by omega
  have h : cutoff d k < Fintype.card W := by
    have cc : (Fintype.card I:ℝ) ≤ Fintype.card W + (d:ℝ) := by
      exact_mod_cast (show Fintype.card I ≤ Fintype.card W + d by omega)
    rw [e] at many
    linarith [rise d hk]
  obtain ⟨j,r,b⟩ := necessary hd hk aw h bw
  refine ⟨j+1,by rw [pow_succ',←r,e],?_⟩
  rw [Nat.add_mul  _ 1,one_mul]
  omega
termination_by n
decreasing_by omega

theorem high (hd : 2 ≤ d) (hn : 2 ≤ n) (alg : AlgebraicIndependent ℚ v)
    (big : (B n + 1)*(C n + 1)*L n ≤ d)
    (many : ((d:ℝ)-1)*L n < Fintype.card I) : Recover n v := by
  by_contra bad
  have p := bpos hn
  have z : cutoff d n ≤ ((d:ℝ)-1)*L n := by
    unfold cutoff
    have a := (le_div_iff₀ (by positivity : 0 < B n+1)).mpr
      (show (C n+1)*L n*(B n+1) ≤ d+C n by linarith [cpos n])
    rw [mul_sub,mul_one_div]
    linarith
  obtain ⟨j,e,u⟩ := necessary hd hn alg (z.trans_lt many) bad
  have l : L n = j+1 := by
    rw [e,L,N,Nat.cast_pow,Nat.cast_ofNat,Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow,log_two]
    ring
  rw [l] at many
  have q : (Fintype.card I:ℝ) ≤ ((j:ℝ)+1)*((d:ℝ)-1) := by
    have w : (Fintype.card I:ℝ) ≤ ((j:ℝ)+1)*↑(d-1) := by exact_mod_cast u
    rwa [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at w
  linarith
end
end Flag50

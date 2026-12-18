import Check119.Lower53Build
namespace Rainbow53
open P50 Finset
variable {d D : ℕ}

open Three52 Double122
variable {I : Type} {A : I → Vec d →ₗ[ℝ] ℝ} {S : Finset I} {n m : ℕ}

theorem pad (a : Amb A S n) (l : n ≤ m) : Amb A S m := by
  induction l with
  | refl => exact a
  | @step k _ ih =>
    obtain ⟨X,Y,ne,h⟩ := ih
    let extend := fun (Z : Fin k → Vec d) (i : Fin (k+1)) => Fin.cases (motive:=fun _ => Vec d) 0 Z i
    have eq (Z) : tail (0 : Fin (k+1)) (extend Z) = Z := by ext j;simp [tail,extend,finSuccEquiv']
    refine ⟨extend X,extend Y,?_,?_⟩
    · intro s
      have t := (cancel (X:=extend X) (Y:=extend Y) 0 0 (by simp [extend])).mp s
      rw [eq,eq] at t
      exact ne t
    intro i hi
    apply (cancel (X:=A i ∘ extend X) (Y:=A i ∘ extend Y) 0 0 (by simp [extend])).mpr
    change Same (A i ∘ tail 0 (extend X)) (A i ∘ tail 0 (extend Y))
    rw [eq,eq];exact h i hi

theorem degenerate [NeZero D] (T : Table D) (h : ¬Spark T) : Amb T univ 7 := by
  unfold Spark at h
  push_neg at h
  obtain ⟨B,b,u,k,nu⟩ := h
  have pos := NeZero.ne D
  have c : (univ \ B).card < 2*(D+1) := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ,Rows,J,C,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨X,Y,ne,p⟩ := triples T (by omega) c
  obtain ⟨t,ht⟩ := Pow50.along X u nu
  let e : Fin (2*3) ≃ (Fin 3 ⊕ Fin 3) := Fintype.equivOfCardEq (by simp)
  apply pad (n:=2*3) _ (by decide)
  refine ⟨join X Y (t • u) ∘ e,join Y X (t • u) ∘ e,?_,?_⟩
  · intro q
    apply separate_blocks X Y (t • u) ne ht
    simpa [Function.comp_assoc] using Pow50.reindex e.symm q
  intro i hi
  apply Pow50.reindex e (Pow50.shift X Y (t • u) (T i) ?_)
  by_cases b' : i ∈ B
  · exact Or.inl (by rw [map_smul,k i b',smul_zero])
  exact Or.inr (p i (mem_sdiff.mpr ⟨hi,b'⟩))

def Base := ∀ (k : ℕ) [NeZero k] (T : Table k), Spark T → Amb T univ 7

theorem seven_rows (base : Base) (A : I → Vec d →ₗ[ℝ] ℝ) (hd : 2 ≤ d)
    (m : S.card ≤ 3*d-1) : Amb A S 7 := by
  classical
  rcases m.lt_or_eq with small|full
  · exact pad (six_rows A hd small) (by decide)
  cases d with
  | zero => omega
  | succ D =>
    letI : NeZero D := ⟨by omega⟩
    let e : Rows D ≃ ↥S := Fintype.equivOfCardEq (by
      simp only [Rows,J,C,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
      omega)
    let T : Table D := fun j => A (e j).val
    have t : Amb T univ 7 := by
      by_cases h : Spark T
      · exact base D T h
      exact degenerate T h
    obtain ⟨X,Y,ne,p⟩ := t
    refine ⟨X,Y,ne,?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have l := p j (mem_univ _)
    unfold T at l
    rw [hj] at l
    exact l

theorem power_rows (base : Base) (A : I → Vec d →ₗ[ℝ] ℝ) (hd : 2 ≤ d)
    (r : ℕ) (m : S.card ≤ (r+3)*(d-1)+2) : Amb A S (7*2^r) := by
  classical
  induction r generalizing S with
  | zero => simp only [pow_zero,mul_one];exact seven_rows base A hd (by omega)
  | succ r ih =>
    obtain ⟨B,sub,b⟩ := exists_subset_card_eq (min_le_left S.card (d-1))
    have c : (S \ B).card ≤ (r+3)*(d-1)+2 := by
      rw [card_sdiff_of_subset sub]
      rw [show r+1+3=r+3+1 by omega,add_mul,one_mul] at m
      omega
    rw [show 7*2^(r+1) = 2*(7*2^r) by ring]
    apply multiply (B:=B) (by omega) (S \ B) _ (ih c)
    intro i hi
    by_cases t : i ∈ B
    · exact Or.inl t
    exact Or.inr (mem_sdiff.mpr ⟨hi,t⟩)
end Rainbow53

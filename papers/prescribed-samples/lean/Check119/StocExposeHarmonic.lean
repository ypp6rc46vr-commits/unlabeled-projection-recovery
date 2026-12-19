import Check119.StocExposePair
namespace StocExpose119
open Finset
variable {m : ℕ} {ι Q D : Type} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]

omit [DecidableEq D] [AddCommGroup D] in
theorem one_win (F : Option Bool → ℕ)
    (hf : F (some true) + (Fintype.card D - 1) * F (some false) = Fintype.card D * F none)
    (p : D → Prop) [DecidablePred p] (r : D) (hr : ∀ d,p d ↔ d = r) :
    ∑ d,F (some (decide (p d))) = Fintype.card D * F none := by
  classical
  rw [← hf,← add_sum_erase _ _ (mem_univ r),decide_eq_true ((hr r).mpr rfl)]
  congr 1
  calc
    _ = ∑ _ ∈ univ.erase r, F (some false) := by
      apply sum_congr rfl
      intro d hd
      rw [decide_eq_false (mt (hr d).mp (mem_erase.mp hd).1)]
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ r),card_univ,smul_eq_mul]

omit [Fintype Q] in
theorem status_step (F : Option Bool → ℕ)
    (hf : F (some true) + (Fintype.card D - 1) * F (some false) = Fintype.card D * F none)
    (a b : D) (u v q : Q) (s : Q → Option D) (hq : s q = none) :
    ∑ d, F (status a b u v (fun x => if x=q then some d else s x)) =
      Fintype.card D * F (status a b u v s) := by
  by_cases eq : u = v
  · simp [status,eq]
  by_cases l : u = q
  · subst q
    cases c : s v with
    | none => simp [status,eq,Ne.symm eq,c,hq]
    | some e =>
      simp only [status,if_neg eq,↓reduceIte,if_neg (Ne.symm eq),c,hq]
      exact one_win F hf (fun d => a+d=b+e) (b+e-a) (fun d =>
        by dsimp only; rw [add_comm a d,eq_sub_iff_add_eq])
  by_cases r : v = q
  · subst q
    cases c : s u with
    | none => simp [status,eq,c,hq]
    | some e =>
      simp only [status,if_neg eq,↓reduceIte,c,hq]
      exact one_win F hf (fun d => a+e=b+d) (a+e-b) (fun d =>
        by dsimp only; rw [eq_comm (a:=a+e),add_comm b d,eq_sub_iff_add_eq])
  simp [status,l,r]

variable (a b : Fin m → D) (u v : Fin m → Q) (reject : ℕ → Bool)

omit [Fintype Q] [Fintype D] in
theorem separate (s : State m Q D) (i : Fin m) (q : Q) (d : D) (z : Option Bool → ℕ) :
    (∑ j,z (flags a b u v (put s (i,q) d) j)) =
    (∑ j ∈ univ.erase i,z (flags a b u v s j)) +
      z (status (a i) (b i) (u i) (v i) (fun x => if x=q then some d else s i x)) := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  congr 1
  · apply sum_congr rfl
    intro j hj
    unfold flags put; simp [(mem_erase.mp hj).1]
  unfold flags put; simp

omit [Fintype Q] in
theorem harmonic : Harmonic (score a b u v reject) := by
  rintro s ⟨i,q⟩ hq
  let r := ∑ j ∈ univ.erase i, free (flags a b u v s j)
  let c := ∑ j ∈ univ.erase i, hits (flags a b u v s j)
  have le : r < m := by
    have z : r ≤ (univ.erase i).card • (1:ℕ) :=
      sum_le_card_nsmul _ _ _ (fun _ _ => by unfold free; split <;> omega)
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at z
    have := i.isLt
    omega
  let F := fun o => price (Fintype.card D) reject m (r+free o) (c+hits o)
  have hf : F (some true) + (Fintype.card D-1) * F (some false) = Fintype.card D * F none := by
    simpa [F,free,hits] using price_step (Fintype.card D) reject m r c le
  refine Eq.trans (b := ∑ d, F (status (a i) (b i) (u i) (v i)
    (fun x => if x=q then some d else s i x))) ?_ ?_
  · apply sum_congr rfl
    intro d _
    rw [score,direct_eq,separate,separate]
  rw [status_step F hf _ _ _ _ _ _ hq,score,direct_eq,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => hits (flags a b u v s j)) (mem_univ i)]
  rfl

end StocExpose119
#print axioms StocExpose119.one_win
#print axioms StocExpose119.status_step
#print axioms StocExpose119.separate
#print axioms StocExpose119.harmonic

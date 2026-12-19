import Check119.StocExposeHarmonic
namespace StocExpose119
open Finset
variable {m : ℕ} {ι Q D : Type} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]
  (a b : ι → Fin m → D) (u v : ι → Fin m → Q) (reject : ι → ℕ → Bool)

omit [Fintype Q] in
theorem all_harmonic : Harmonic (fun s => ∑ i, score (a i) (b i) (u i) (v i) (reject i) s) := by
  intro s e h
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => harmonic (a i) (b i) (u i) (v i) (reject i) s e h

omit [Fintype Q] in
theorem all_full (f : Table m Q D) :
    (∑ i, score (a i) (b i) (u i) (v i) (reject i) (full f)) =
      Fintype.card D ^ m * cost (fun i => badPair (a i) (b i) (u i) (v i) (reject i)) f := by
  simp only [score_full,cost,mul_sum]

theorem conditional (s : State m Q D) :
    Fintype.card (Table m Q D) * (∑ i, score (a i) (b i) (u i) (v i) (reject i) s) =
      Fintype.card D ^ m * avg (cost (fun i => badPair (a i) (b i) (u i) (v i) (reject i))) s :=
  exact_score _ (all_harmonic a b u v reject) _ _ (all_full a b u v reject) s

theorem fast_pairs (labels : List D) (all : ∀ d,d ∈ labels)
    (l : List (Index m Q)) (cover : ∀ e,e ∈ l)
    (h : (∑ i, ((univ.filter (badPair (a i) (b i) (u i) (v i) (reject i))).card : ℝ)) <
      (Fintype.card (Table m Q D) : ℝ)) :
    ∀ i, ¬badPair (a i) (b i) (u i) (v i) (reject i)
      (construct (fun s => ∑ i, score (a i) (b i) (u i) (v i) (reject i) s) labels l) :=
  fast _ _ (all_harmonic a b u v reject) _ (Nat.pow_pos Fintype.card_pos)
    (all_full a b u v reject) labels all l cover h

end StocExpose119
#print axioms StocExpose119.all_harmonic
#print axioms StocExpose119.all_full
#print axioms StocExpose119.conditional
#print axioms StocExpose119.fast_pairs

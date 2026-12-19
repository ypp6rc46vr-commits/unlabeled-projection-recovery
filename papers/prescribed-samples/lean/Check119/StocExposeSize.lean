import Check119.StocExposeRun
namespace StocExpose119
open Finset

variable {m : ℕ} {ι Q D : Type} [Fintype ι] [Fintype Q] [DecidableEq Q]
  [Fintype D] [DecidableEq D] [AddCommGroup D]
  (a b : ι → Fin m → D) (u v : ι → Fin m → Q) (reject : ι → ℕ → Bool)

def scan {A : Type} [Fintype A] (e : A ≃ Fin (Fintype.card A)) := List.ofFn e.symm

theorem cover {A : Type} [Fintype A] (e : A ≃ Fin (Fintype.card A)) (d : A) :
    d ∈ scan e := List.mem_ofFn.mpr ⟨e d,e.symm_apply_apply d⟩

def poly (w : ℕ) := budget w (w^2) w w

theorem bound_mono {j k : ℕ} (le : j ≤ k) : bound j ≤ bound k := by
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ le)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 le) 9)) (Nat.mul_le_mul_left 5 le)) _

theorem budget_size (n q I N m : ℕ) (hm : 0 < m) (hn : 0 < n) (hs : n ≤ N)
    (hq : q ≤ N) (hi : I ≤ N^2) : budget m I n (m*q) ≤ poly (m*N) := by
  have b := Nat.le_mul_of_pos_left N hm
  have a := Nat.le_mul_of_pos_right m (hn.trans_le hs)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) (Nat.succ_le_succ
    (Nat.mul_le_mul (hs.trans b) (Nat.succ_le_succ
      (Nat.mul_le_mul (hi.trans (Nat.pow_le_pow_left b _)) (Nat.succ_le_succ (bound_mono a))))))

theorem output_size (de : D ≃ Fin (Fintype.card D)) (ie : Index m Q ≃ Fin (Fintype.card (Index m Q)))
    (N : ℕ) (hm : 0 < m) (hs : Fintype.card D ≤ N) (hq : Fintype.card Q ≤ N)
    (hi : Fintype.card ι ≤ N^2)
    (h : (∑ i, ((univ.filter (badPair (a i) (b i) (u i) (v i) (reject i))).card : ℝ)) <
      (Fintype.card (Table m Q D) : ℝ)) :
    let z := run a b u v reject (scan de) (scan ie)
    (∀ i, ¬badPair (a i) (b i) (u i) (v i) (reject i) z.1) ∧ z.2 ≤ poly (m*N) := by
  obtain ⟨good,le⟩ := verified a b u v reject _ (cover de) _ (cover ie) h
  refine ⟨good,le.trans ?_⟩
  simp only [scan,List.length_ofFn,Index,Fintype.card_prod,Fintype.card_fin]
  exact budget_size _ _ _ _ _ hm Fintype.card_pos hs hq hi

end StocExpose119
#print axioms StocExpose119.cover
#print axioms StocExpose119.bound_mono
#print axioms StocExpose119.budget_size
#print axioms StocExpose119.output_size

import Check119.Lower53Extend
import Check119.Box53Main
import Check119.Hept52Main
namespace Rainbow53
open P50 Finset
variable {d D : ℕ}

open Flag50 Hept52
variable {I : Type} [Fintype I] {q m n : ℕ}

theorem full_spark : Base := by
  intro k inst T h
  obtain ⟨a,b,⟨nz,w,s⟩,p⟩ := build T h
  obtain ⟨F,gap⟩ := Box53.separate a b nz w s
  exact ⟨cloud a b,cloud b a,from_test a b F gap,fun i _ => p i⟩

theorem seven (hd : 2 ≤ d) (hm : Fintype.card I ≤ 3*d-1) (v : I × Fin d → ℝ) :
    ¬ Recover 7 v :=
  Three52.obstruction (seven_rows full_spark _ hd (by rwa [card_univ]))

theorem expanded (hd : 2 ≤ d) (hq : 3 ≤ q) (hn : 7*2^(q-3) ≤ n)
    (hm : Fintype.card I ≤ q*(d-1)+2) (v : I × Fin d → ℝ) : ¬ Recover n v := by
  apply Three52.obstruction
  apply pad _ hn
  exact power_rows full_spark _ hd (q-3) (by rwa [card_univ,Nat.sub_add_cancel hq])

theorem obstruction (hd : 2 ≤ d) (hq : 3 ≤ q) (hn : 7*2^(q-3) ≤ n)
    (v : Fin m × Fin d → ℝ) (ok : Recover n v) : q*(d-1)+3 ≤ m := by
  by_contra! small
  exact expanded hd hq hn (by rw [Fintype.card_fin];omega) v ok

theorem interval (hd : 17 ≤ d) :
    IsLeast (someRows d) (minimum d) ∧ IsLeast (typicalRows d) (typical d) ∧
    3*d ≤ minimum d ∧ minimum d ≤ typical d ∧ typical d ≤ 3*d+3 := by
  obtain ⟨lo,hi,_,le,ub⟩ := Hept52.threshold hd
  obtain ⟨v,ok⟩ := lo.1
  exact ⟨lo,hi,le_of_not_gt (fun h => seven (by omega) (by rw [Fintype.card_fin];omega) v ok),le,ub⟩
end Rainbow53

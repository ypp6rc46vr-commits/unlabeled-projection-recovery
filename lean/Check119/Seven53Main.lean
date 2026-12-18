import Check119.Axes53All
import Check119.Mid53Main
import Check119.Seven53High
import Check119.Lower53Main
set_option maxHeartbeats 3000000
namespace Seven53
open P50 Flag50 Finset MeasureTheory
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}

theorem narrow {d r p : ℕ} (hd : 32 ≤ d) (a : 3 ≤ r) (b : r ≤ p+6) (t : 2 ≤ p) (u : p ≤ 6)
    (bill : p*(3*d) < d*r + price 6 6 r p) :
    (p=2 ∧ (r=6 ∨ r=7 ∨ r=8)) ∨ (p=3 ∧ r=9) := by
  have hi : r ≤ 12 := by omega
  interval_cases p <;> interval_cases r <;> norm_num [price] at * <;> omega

theorem Case.impossible (c : Case v X Y σ) : False := by
  have hd := c.hd
  have m := c.m
  have lo : 3 ≤ dim X Y := by
    by_contra! small
    have := Hept52.exclude_two v c.alg X Y c.off σ c.z (by omega)
    omega
  have pos (g) : 2 ≤ rank X Y g := by
    have := c.pos g
    by_contra! no
    exact c.axis (g:=g) lo (by omega)
  have non : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ];omega)
  obtain ⟨i,_,l⟩ := exists_min_image univ (fun i => rank X Y (σ i)) non
  have t := Q122.total_lb (fun j => rank X Y (σ j)) (rank X Y (σ i)) (fun j => l j (mem_univ _))
  have cap := c.cap (σ i)
  obtain ⟨a,b⟩ := bounds X Y (σ i) c.cx c.cy
  rcases narrow hd lo a (pos _) b (by rw [←m]; exact t.trans_lt cap) with ⟨k,r|r|r⟩|⟨k,r⟩
  · exact c.six r (fun _ => pos _) ⟨i,k⟩
  · exact c.excludeSeven r k pos
  · exact c.excludeEight r k (fun _ => pos _)
  exact c.excludeNine r k (fun j => k.ge.trans (l j (mem_univ _)))

theorem uniform (hd : 32 ≤ d) (v : Fin (3*d) × Fin d → ℝ)
    (alg : AlgebraicIndependent ℚ v) : Recover 7 v := by
  by_contra bad
  obtain ⟨X,Y,σ,c⟩ := setup v alg hd bad
  exact c.impossible

theorem almost_all (hd : 32 ≤ d) :
    ∀ᵐ v : Fin (3*d) × Fin d → ℝ ∂volume, Recover 7 v :=
  (Q122.ae_independent _).mono (uniform hd)

theorem exact_rows (hd : 32 ≤ d) :
    IsLeast {m : ℕ | ∃ v : Fin m × Fin d → ℝ, Recover 7 v} (3*d) ∧
    IsLeast {m : ℕ | ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover 7 v} (3*d) := by
  have lo (m : ℕ) (v : Fin m × Fin d → ℝ) (ok : Recover 7 v) : 3*d ≤ m :=
    le_of_not_gt (fun h => Rainbow53.seven (by omega) (by rw [Fintype.card_fin];omega) v ok)
  have hi := almost_all hd
  refine ⟨⟨hi.exists,?_⟩,⟨hi,?_⟩⟩
  · rintro m ⟨v,h⟩;exact lo m v h
  intro m h
  obtain ⟨v,hv⟩ := (show ∀ᵐ v : Fin m × Fin d → ℝ ∂volume, Recover 7 v from h).exists
  exact lo m v hv

theorem threshold (hd : 32 ≤ d) : Hept52.minimum d=3*d ∧ Hept52.typical d=3*d := by
  obtain ⟨a,b,_⟩ := Hept52.threshold (d:=d) (by omega)
  exact ⟨a.unique (exact_rows hd).1,b.unique (exact_rows hd).2⟩
end Seven53

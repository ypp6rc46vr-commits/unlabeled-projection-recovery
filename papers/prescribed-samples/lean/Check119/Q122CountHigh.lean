import Check119.Q122CountWitness
namespace Q122Count
noncomputable section
open Finset Equiv Module Cube122
variable {I : Type} [Fintype I] {d : ℕ}
  {X Y : S → Space d} {σ : I → Perm S}

theorem fewLow (rk : 5 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ j,X j=0) (cy : ∑ j,Y j=0)
    (edge : ∀ j k, (univ.filter fun i => σ i j = k).card ≤ d-1)
    (T : Finset I) (lo : ∀ i ∈ T, finrank ℝ (line X Y (σ i)) ≤ 2) :
    T.card ≤ 2*(d-1) := by
  rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨c,nz,_⟩ := witness _ (lo i hi)
  have dim : finrank ℝ (relation X Y) = 1 :=
    (small rk cx cy).antisymm (finrank_pos_iff_exists_ne_zero.mpr ⟨c,nz⟩)
  have z : sums c.val = 0 := c.property.1
  have nn : c.val.1 ≠ 0 ∨ c.val.2 ≠ 0 := by
    by_contra! bad
    exact nz (Subtype.ext (Prod.ext bad.1 bad.2))
  refine annihilator edge _ _ (congrArg Prod.fst z) (congrArg Prod.snd z) nn T (fun j hj k => ?_)
  obtain ⟨p,hp,law⟩ := witness _ (lo j hj)
  obtain ⟨r,e⟩ := exists_smul_eq_of_finrank_eq_one dim hp c
  rw [←e]
  change r*p.val.1 k = -(r*p.val.2 (σ j k))
  rw [law,mul_neg]

theorem high (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2)
    (rk : 5 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ j,X j=0) (cy : ∑ j,Y j=0)
    (edge : ∀ j k, (univ.filter fun i => σ i j = k).card ≤ d-1) :
    ∃ i, 3 ≤ finrank ℝ (line X Y (σ i)) := by
  by_contra! z
  have u := fewLow rk cx cy edge univ (fun i _ => Nat.le_of_lt_succ (z i))
  rw [card_univ,m] at u
  omega
end
end Q122Count
#print axioms Q122Count.fewLow
#print axioms Q122Count.high

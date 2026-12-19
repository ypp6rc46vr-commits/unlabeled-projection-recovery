import Check119.Q122CountMain
namespace Q122Count
open Finset Equiv Tri119
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Fin 4 → Fin d → ℝ} {σ : I → Perm (Fin 4)}

def kills (a b : Fin 4 → ℝ) (τ : Perm (Fin 4)) :=
  ∀ s t : Fin 4 → ℝ, (∑ j, s j) = 0 → (∑ j, t j) = 0 → (∀ j, s j = t (τ j)) →
    (∑ j, a j*s j) + (∑ j, b j*t j) = 0

theorem kills_iff {a b : Fin 4 → ℝ} (ha : (∑ j, a j) = 0) (hb : (∑ j, b j) = 0)
    (τ : Perm (Fin 4)) : kills a b τ ↔ ∀ j, a j = - b (τ j) := by
  let c := fun j => a j + b (τ j)
  have eq (s t : Fin 4 → ℝ) (e : ∀ j, s j = t (τ j)) :
      (∑ j, a j*s j) + (∑ j, b j*t j) = ∑ j, c j*s j := by
    simp only [c,add_mul,sum_add_distrib]
    congr 1
    symm
    exact Fintype.sum_equiv τ _ _ fun j => by rw [e]
  constructor
  · intro k
    have ec (x y) : c x = c y := by
      let s := fun j => (if j=x then (1:ℝ) else 0) - (if j=y then 1 else 0)
      let t := fun j => s (τ.symm j)
      have z : ∑ j, s j = 0 := by simp [s,sum_sub_distrib]
      have u : (∑ j, t j) = 0 := (Equiv.sum_comp τ.symm s).trans z
      have p : ∀ j, s j = t (τ j) := fun j => by simp [t]
      have law := k s t z u p
      rw [eq s t p] at law
      simpa [s,mul_sub,mul_ite,sum_sub_distrib,sub_eq_zero] using law
    have sum : ∑ j, c j = 0 := by
      simp only [c,sum_add_distrib,Equiv.sum_comp τ b,ha,hb,add_zero]
    intro j
    have h : ∑ _k : Fin 4, c j = 0 := (sum_congr rfl (fun k _ => ec j k)).trans sum
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    unfold c at h
    norm_num at h
    linarith
  intro law s t _ _ p
  rw [eq s t p]
  exact sum_eq_zero fun j _ => by simp [c,law]

theorem byTwo (edge : ∀ j k, (univ.filter fun i => σ i j = k).card ≤ d-1)
    (S : Finset I) (j : Fin 4) (T : Finset (Fin 4)) (small : T.card ≤ 2)
    (maps : ∀ i ∈ S, σ i j ∈ T) : S.card ≤ 2*(d-1) := by
  apply le_trans _ (Nat.mul_le_mul_right _ small)
  refine bins (g:=fun i => σ i j) maps _ (fun k _ => le_trans ?_ (edge j k))
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem annihilator (edge : ∀ j k, (univ.filter fun i => σ i j = k).card ≤ d-1)
    (a b : Fin 4 → ℝ) (ha : (∑ j, a j) = 0) (_hb : (∑ j, b j) = 0)
    (nz : a ≠ 0 ∨ b ≠ 0) (S : Finset I) (serves : ∀ i ∈ S, ∀ j, a j = -b (σ i j)) :
    S.card ≤ 2*(d-1) := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have nc : ∃ x y, a x ≠ a y := by
    by_contra! h
    have az : a = 0 := by
      funext x
      have r : ∑ _y : Fin 4, a x = 0 := (sum_congr rfl (fun y _ => h x y)).trans ha
      simpa using r
    have bz : b = 0 := by
      funext y
      simpa [az] using (serves i hi ((σ i).symm y)).symm
    exact nz.elim (fun p => p az) (fun p => p bz)
  obtain ⟨x,y,h⟩ := nc
  let T := fun j => univ.filter (fun k => a j = -b k)
  have dis : Disjoint (T x) (T y) :=
    disjoint_left.mpr fun k u z => h ((mem_filter.mp u).2.trans (mem_filter.mp z).2.symm)
  have q := card_le_univ (T x ∪ T y)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at q
  have t (j) (s : (T j).card ≤ 2) : S.card ≤ 2*(d-1) :=
    byTwo edge S j (T j) s (fun k hk => mem_filter.mpr ⟨mem_univ _,serves k hk j⟩)
  by_cases z : (T x).card ≤ 2
  · exact t x z
  exact t y (by omega)

theorem serviceBound (edge : ∀ j k, (univ.filter fun i => σ i j = k).card ≤ d-1)
    (a b : Fin 4 → ℝ) (ha : (∑ j, a j) = 0) (hb : (∑ j, b j) = 0)
    (nz : a ≠ 0 ∨ b ≠ 0) (S : Finset I) (serves : ∀ i ∈ S, kills a b (σ i)) :
    S.card ≤ 2*(d-1) :=
  annihilator edge a b ha hb nz S fun i hi => (kills_iff ha hb _).mp (serves i hi)
end Q122Count
#print axioms Q122Count.kills_iff
#print axioms Q122Count.byTwo
#print axioms Q122Count.annihilator
#print axioms Q122Count.serviceBound

namespace Q122Count
open Finset Equiv Tri119
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Fin 4 → Fin d → ℝ} {σ : I → Perm (Fin 4)}

omit [Fintype I] in
theorem lineBound (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (w : Fin d → ℝ) (nw : w ≠ 0) (S : Finset I)
    (parallel : ∀ i ∈ S, ∃ a, ∃ r : ℝ, w = r • (X a - Y (σ i a))) :
    S.card ≤ d-1 := by
  by_contra! p
  have q (i) (hi : i ∈ S) : proj v w i = 0 := by
    obtain ⟨a,r,e⟩ := parallel i hi
    rw [e]
    have z : proj v (X a - Y (σ i a)) i = 0 := by
      unfold proj
      simp only [Pi.sub_apply,smul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr (h i a)
    have t (x : Fin d → ℝ) : proj v (r • x) i = r * proj v x i := by
      simp [proj,mul_sum,mul_left_comm r]
    rw [t,z,mul_zero]
  exact nw (funext (sp S (by omega) w q))
end Q122Count
#print axioms Q122Count.lineBound

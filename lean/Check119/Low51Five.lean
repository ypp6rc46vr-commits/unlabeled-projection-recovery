import Check119.Low51Grid
namespace Low51
open F51 P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem Config.no_five_axis (c : Config v X Y σ) (r : dim X Y = 5) (g : Perm 4) : rank X Y g ≠ 1 := by
  intro a
  let S := univ.filter fun i => rank X Y (σ i) ≤ 2
  have b : S.card ≤ d-1 := by
    apply Low51.axis_cap c g S
    intro i hi
    by_contra no
    have := (mem_filter.mp hi).2
    have := away_five c.cx c.off r.ge a no
    omega
  have lo (i : I) : 3 ≤ rank X Y (σ i)+(if i ∈ S then 2 else 0) := by
    have := c.pos (σ i)
    simp [S];split <;> omega
  have q := sum_le_sum (s:=univ) (fun i _ => lo i)
  rw [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,sum_ite_mem,univ_inter,sum_const,smul_eq_mul] at q
  have u := c.cap g
  rw [r,a] at u
  norm_num [price] at u
  have := c.hd
  omega

theorem five (c : Config v X Y σ) (r : dim X Y=5) : False := by
  let p i := rank X Y (σ i)
  let S := univ.filter fun i => p i=2
  let D i := dual X Y (σ i)
  have hd : 5 ≤ d := by have z : dim X Y ≤ d := (Submodule.finrank_le (hull X Y)).trans (by simp [Vec]); omega
  have m := c.m
  have no := c.no_five_axis r
  have pos (i) : 2 ≤ p i := Nat.lt_of_le_of_ne (c.pos _) (no _).symm
  have lo : 3 * Fintype.card I ≤ (∑ i,p i)+S.card := Q122.cost_lb p 2 pos
  have eq (i) (hi : i ∈ S) : rank X Y (σ i)=2 := (mem_filter.mp hi).2
  obtain ⟨i,hi⟩ : S.Nonempty := by
    by_contra z
    rw [not_nonempty_iff_eq_empty.mp z,card_empty] at lo
    have e (i) : 3 ≤ p i := Nat.lt_of_le_of_ne (pos i) (fun t => z ⟨i,mem_filter.mpr ⟨mem_univ _,t.symm⟩⟩)
    have hi (i) : p i ≤ 4 := (bounds X Y _ c.cx c.cy).2
    by_cases h : ∃ i,p i=3
    · obtain ⟨i,h⟩ := h
      have b := c.cap (σ i)
      rw [r,show rank X Y (σ i)=3 from h] at b
      change (∑ j,p j) < d*5+13 at b
      omega
    push Not at h
    have f (i) : p i=4 := by have := h i;have := e i;have := hi i;omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have b := c.cap (σ i)
    rw [r,show rank X Y (σ i)=4 from f i] at b
    change (∑ j,p j) < d*5+15 at b
    have := Q122.total_lb p 4 (fun i => (f i).ge)
    omega
  have u := c.cap (σ i)
  rw [r,eq i hi] at u
  change (∑ i,p i)<d*5+9 at u
  have q : count (D i) = 3 := by
    have := count_dual X Y (σ i);have := eq i hi;unfold D;omega
  obtain ⟨j,hj,ne⟩ : ∃ j ∈ S,D i≠D j := by
    by_contra! all
    have h := shared σ c.edge (D i) q.ge S (fun j hj => (all j hj).le.trans inf_le_right)
    omega
  obtain ⟨ij,cap⟩ := five_pair c r (eq i hi) (eq j hj) ne
  change count (D i ⊓ D j) = 2 at ij
  change (∑ i,p i) < d*5+6 at cap
  have big : 2*(d-1)<S.card := by omega
  obtain ⟨k,hk,t⟩ : ∃ k ∈ S, ¬D i ⊓ D j ≤ D k := by
    by_contra! h
    exact big.not_ge (thin c S _ ij.ge fun k hk => (h k hk).trans inf_le_right)
  have ik : D i ≠ D k := fun e => t (inf_le_left.trans e.le)
  have jk : D j ≠ D k := fun e => t (inf_le_right.trans e.le)
  have e : count (K X Y)=4 := by have : dim X Y + count (K X Y)=9 := dimK X Y c.cx;omega
  obtain ⟨w,sp,wa,wb,wc⟩ := triad (D i) (D j) (D k) (K X Y)
    (base_dual c _) (base_dual c _) (base_dual c _) inf_le_left inf_le_left
    ij (five_pair c r (eq j hj) (eq k hk) jk).1 (five_pair c r (eq i hi) (eq k hk) ik).1 t e
  have g : F51Cube.Grid (F51Grid.left w) (F51Grid.right w) := by
    intro l
    fin_cases l
    · exact ⟨σ i,fun a s ns => (graph _ _).mp (wa s ns).2 a⟩
    · exact ⟨σ j,fun a s ns => (graph _ _).mp (wb s ns).2 a⟩
    exact ⟨σ k,fun a s ns => (graph _ _).mp (wc s ns).2 a⟩
  have rat := (Grid.split c r no w sp g).resolve_left big.not_ge
  obtain ⟨E,z⟩ := Q122.rational_field
  have cost := transfer c (rat E) z
  rw [r] at cost
  change (∑ i,p i)<d*5+0 at cost
  have := Q122.total_lb p 2 pos
  omega

end Low51

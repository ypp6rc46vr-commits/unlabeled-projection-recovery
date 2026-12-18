import Check119.Seven53Base
import Check119.Hept52Far
import Check119.HeptFlat52
set_option maxHeartbeats 1700000
namespace Seven53.Case
open P50 Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h : Perm 6}

theorem full_dual (c : Case v X Y σ) (p : dim X Y=rank X Y g+6) : K X Y ≤ L g := by
  have a := count_dual X Y g
  have b : dim X Y + count (K X Y)=13 := dimK X Y c.cx
  exact inf_eq_left.mp (eq_of_le_of_finrank_eq inf_le_left
    (show count (dual X Y g)=count (K X Y) by omega))

theorem pay_three (c : Case v X Y σ) (r : dim X Y=8) (a : rank X Y g=2)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) (i : I) (t : rank X Y (σ i)=3) :
    3 ≤ Hept52.buys g (σ i) := by
  by_contra! few
  have kg := c.full_dual (g:=g) (by omega)
  have x : count (dual X Y g)=5 := by have := count_dual X Y g;omega
  have y : count (dual X Y (σ i))=4 := by have := count_dual X Y (σ i);omega
  obtain ⟨_,low,_,high,_,bill⟩ := two_bound c g (σ i)
  have j : count (dual X Y g ⊓ dual X Y (σ i))=4 := by
    rw [show dual X Y g=K X Y from inf_eq_left.mpr kg,inf_of_le_right (show dual X Y (σ i) ≤ K X Y from inf_le_left),y]
  have u : 2*count (L g ⊓ L (σ i)) ≤ 7 + Hept52.buys g (σ i) := Hept52.buys_bound _ _
  have e : count (L g ⊓ L (σ i))=4 := by omega
  rw [r,x,y,e,j] at bill
  norm_num [fee,cost] at bill
  let S := univ.filter fun l => rank X Y (σ l)=2
  have lim : (insert i S).card ≤ d-1 := by
    apply HeptFlat52.shared σ c.edge (dual X Y (σ i)) y.ge
    intro l hl
    rcases mem_insert.mp hl with rfl|z
    · exact inf_le_right
    have := (mem_filter.mp z).2
    exact le_trans inf_le_left (c.full_dual (by omega))
  rw [card_insert_of_notMem (by simp [S,t])] at lim
  have q : 3 * Fintype.card I ≤ (∑ l,rank X Y (σ l))+S.card :=
    Q122.cost_lb _ 2 pos
  have := c.m
  omega

theorem excludeEight (c : Case v X Y σ) (r : dim X Y=8) (a : rank X Y g=2)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) : False := by
  have hd := c.hd
  have m := c.m
  have cap := c.cap g
  rw [r,a] at cap
  norm_num [price] at cap
  have z : count (K X Y)=5 := by
    have : dim X Y + count (K X Y)=13 := dimK X Y c.cx
    omega
  have lim : (univ.filter fun i => rank X Y (σ i)=2).card ≤ d-1 := by
    apply HeptFlat52.shared σ c.edge (K X Y) (show 4 ≤ count (K X Y) by omega)
    intro l hl
    have := (mem_filter.mp hl).2
    exact c.full_dual (by omega)
  have pay := Hept52.buys_total c.edge univ g
  have b := sum_le_sum (s:=univ) (show ∀ i ∈ univ,
      12 ≤ Hept52.buys g (σ i) + 3 * rank X Y (σ i) + 3*(if rank X Y (σ i)=2 then 1 else 0) by
    intro i _
    have := pos i
    have t := Hept52.buys_bound g (σ i)
    have e : 2 * count (L g ⊓ L (σ i)) ≤ 7 + Hept52.buys g (σ i) := t
    have l : count (dual X Y (σ i)) ≤ count (L g ⊓ L (σ i)) :=
      mono (inf_le_inf_right _ (c.full_dual (g:=g) (by omega)))
    have w := count_dual X Y (σ i)
    have u := c.pay_three r a pos i
    split <;> omega)
  simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at b
  omega
end Seven53.Case

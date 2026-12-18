import Check119.Hept52Parity
set_option maxHeartbeats 900000
namespace Pack53
open Pack52 Finset Equiv Equiv.Perm
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → R} {p q : R}

theorem odd_two (s : sign p= -1) (m : p.support.card < 4) : p.support.card=2 := by
  have l : p≠1 := by
    intro e;rw [e,map_one] at s;exact (by decide : (1:ℤˣ)≠ -1) s
  have n := two_le_card_support_of_ne_one l
  have a : p.support.card ≠ 3 := by
    intro e
    have g := (card_support_eq_three_iff.mp e).sign
    rw [s] at g
    exact (by decide : (-1:ℤˣ)≠1) g
  omega

theorem split_swap {x : Lbl} (s : sign p=1) (m : p.support.card ≤ 4)
    (t : x ∈ p.support) : ((swap x (p x))*p).support.card=2 := by
  apply odd_two
  · rw [map_mul,s,mul_one,sign_swap (mem_support.mp t).symm]
  exact lt_of_lt_of_le (card_support_swap_mul (mem_support.mp t)) m

theorem decompose (s : sign p=1) (m : p.support.card=4) :
    ∃ a b : R,a.support.card=2 ∧ b.support.card=2 ∧
      p.support=a.support ∪ b.support ∧
      (∀ x ∈ a.support,p x=a x) ∧ (∀ x ∈ b.support,p x=b x) := by
  obtain ⟨x,t⟩ := card_pos.mp (show 0<p.support.card by omega)
  let a := Equiv.swap x (p x)
  let b := a*p
  have u : a.support.card=2 := card_support_swap (mem_support.mp t).symm
  have v : b.support.card=2 := split_swap s m.le t
  have eq : p=a*b := by simp [b,a,←mul_assoc]
  have sub : p.support ⊆ a.support ∪ b.support := by rw [eq];exact support_mul_le a b
  have c := card_le_card sub
  have l := card_union_add_card_inter a.support b.support
  have dj : _root_.Disjoint a.support b.support := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨a,b,u,v,eq_of_subset_of_card_le sub (by omega),?_,?_⟩
  · intro i hi
    rw [eq,mul_apply,notMem_support.mp (disjoint_left.mp dj hi)]
  intro i hi
  rw [eq,mul_apply,notMem_support.mp (disjoint_left.mp dj.symm (apply_mem_support.mpr hi))]

theorem near_swap {a : R} {x : Lbl} (s : sign q=1) (m : q.support.card ≤ 4)
    (u : a.support.card=2) (t : x ∈ a.support) (e : q x=a x) : (a⁻¹*q).support.card=2 := by
  have n : x ∈ q.support := mem_support.mpr (e ▸ mem_support.mp t)
  have k : a⁻¹=Equiv.swap x (q x) := by
    obtain ⟨i,j,h,rfl⟩ := card_support_eq_two.mp u
    rw [support_swap h] at t
    rw [e,swap_inv]
    rcases mem_insert.mp t with rfl|t
    · simp
    rw [mem_singleton.mp t,swap_apply_right,swap_comm]
  rw [k];exact split_swap s m n

theorem outside (m : p.support.card=4) (d : (moves p q).card ≤ 4)
    (x : Lbl) (n : x ∉ p.support) (t : x ∈ q.support) :
    ∃ i ∈ p.support,q i=p i := by
  by_contra! no
  have sub : insert x p.support ⊆ moves p q := by
    intro i hi
    rcases mem_insert.mp hi with rfl|y
    · exact mem_filter.mpr ⟨mem_univ _,by rw [notMem_support.mp n];exact (mem_support.mp t).symm⟩
    exact mem_filter.mpr ⟨mem_univ _,(no i y).symm⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem n] at h
  omega
end Pack53

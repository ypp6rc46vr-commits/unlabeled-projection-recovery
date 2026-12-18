import Check119.Small51Price
import Check119.Triple51Pair
set_option maxHeartbeats 1400000
namespace Small51
open P50 F51 Iso51 Module Submodule Algebra Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
  {A D : Sub} {t : ℕ}

structure Extends (A : Sub) : Prop where
  single : ∀ {D t k}, Price D t → D ≤ A → count D=k → count A=k+1 → Price A (t+(8-2*k))
  double : ∀ {D t k}, Price D t → D ≤ A → count D=k → count A=k+2 → Price A (t+(13-4*k))

theorem relax {u : ℕ} (p : Price A t) (h : t ≤ u) : Price A u := by
  obtain ⟨E,g,l⟩ := p
  exact ⟨E,g,l.trans (Nat.cast_le.mpr h)⟩
theorem limit (c : Low51.Config v X Y σ) (p : Price (M X Y) t) :
    (∑ i,rank X Y (σ i)) < d*dim X Y + t := by
  obtain ⟨E,g,l⟩ := p
  exact charge c g l

theorem plain (c : Low51.Config v X Y σ) (hd : d=4) (ext : Extends (M X Y))
    (no : ∀ i,rank X Y (σ i)≠1) : False := by
  subst d
  let p i := rank X Y (σ i)
  let S := univ.filter fun i => p i=2
  have co : Fintype.card I=10 := c.m
  have lo := c.middle.1
  have hi : dim X Y ≤ 4 := (finrank_le (hull X Y)).trans (by simp [Vec])
  have iso := isotropic c rfl
  have size := md c.cx Y
  have pos (i) : 2 ≤ p i := Nat.lt_of_le_of_ne (c.pos _) (no i).symm
  have sub (i) (hi : i ∈ S) : rank X Y (σ i)=2 := (mem_filter.mp hi).2
  have cap (t) (pr : Price (M X Y) t) : (∑ i,p i)<4*dim X Y+t := limit c pr
  have all := Q122.total_lb p 2 pos
  have l : 3*Fintype.card I ≤ (∑ i,p i) + S.card := Q122.cost_lb p 2 pos
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega)
  rcases (show dim X Y=3 ∨ dim X Y=4 by omega) with r|r
  · have z : count (Q X Y (σ i)) + p i=dim X Y+1 := qd c.cx Y _
    obtain ⟨j,hj⟩ : S.Nonempty := by
      have t := c.cap (σ i)
      have u : (∑ i,p i)<4*3+price 4 4 3 (p i) := by rw [←r];exact t
      have h := pos i
      have b : p i ≤ 4 := (bounds X Y _ c.cx c.cy).2
      apply card_pos.mp
      interval_cases p i <;> norm_num [price] at u <;> omega
    have q : count (Q X Y (σ j))=2 := by have := qd c.cx Y (σ j);have := sub j hj;omega
    have z' := basic X Y (σ j)
    rw [q] at z'
    have := cap _ (ext.double z' inf_le_left q (by omega))
    omega
  have m : count (M X Y)=5 := by omega
  obtain ⟨j,hj⟩ : S.Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n,card_empty] at l
    by_cases t : ∃ j,p j=3
    · obtain ⟨j,t⟩ := t
      have q : count (Q X Y (σ j))=2 := by have := qd c.cx Y (σ j);unfold p at t;omega
      have := cap _ (coarse iso m q)
      omega
    push Not at t
    have w := Q122.total_lb p 4 (fun j => by
      have := pos j; have := t j
      have : p j≠2 := fun e => n ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      omega)
    have f : p i=4 := by
                           have := pos i; have := t i
                           have : p i≠2 := fun e => n ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
                           have : p i ≤ 4 := (bounds X Y _ c.cx c.cy).2
                           omega
    have q : (∑ i,p i)<4*dim X Y+price 4 4 (dim X Y) (p i) := c.cap _
    rw [r,f] at q
    norm_num [price] at q
    omega
  have dimS (j) (h : j ∈ S) : count (Q X Y (σ j))=3 := by
    have := qd c.cx Y (σ j);have := sub j h;omega
  have z := basic X Y (σ j)
  rw [dimS j hj] at z
  have u := cap _ (ext.double z inf_le_left (dimS j hj) m)
  obtain ⟨x,hx,y,hy,e⟩ := Triple51.pair c.edge S (by omega)
  rcases paired (g:=σ x) (h:=σ y) iso (dimS x hx) (by rw [dimS y hy,m]) e with a|a
  · rw [m] at a
    have := cap _ a;omega
  have := cap _ (ext.double (relax a e) inf_le_left (dimS x hx) m)
  omega
end Small51

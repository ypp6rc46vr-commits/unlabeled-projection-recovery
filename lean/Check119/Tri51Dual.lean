import Check119.Tri51Select
import Check119.Dual51
namespace Tri51.Config
open P50 P50Perm F51 Iso51 Small51 Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
    {g h : Perm 4}

theorem two_axes (c : Config v X Y σ) (a : rank X Y g=1) (b : rank X Y h=1)
    (n : ¬line X Y g ≤ line X Y h) : False := by
  obtain ⟨f,w⟩ := c.apart g h
  let l i := σ (f i)
  have edge (x y) : ∃ i,l i x ≠ y := by
    by_contra! t
    have q : (univ.filter fun i => l i x=y).card ≤ 2 := c.edges f x y
    simp [t] at q
  have two (i) : rank X Y (l i) = 2 := by
    have lo : 1 ≤ rank X Y (l i) := c.pos _
    have hi : rank X Y (l i) ≤ 2 := c.small_rank _
    by_contra ne
    rcases axes_three c.cx c.off c.middle.1 a b (by omega : rank X Y (l i)=1) with e|e|e
    · exact n e.le
    · exact (w i).1 e.le
    exact (w i).2 e.le
  obtain ⟨j,sub⟩ := c.pair_info a b n
  have ag : count (K X Y ⊓ L g)=4 := by
    have : rank X Y g+count (K X Y ⊓ L g)=5 := count_dual X Y g;omega
  have ah : count (K X Y ⊓ L h)=4 := by
    have : rank X Y h+count (K X Y ⊓ L h)=5 := count_dual X Y h;omega
  have p := Dual51.bound (K X Y) g h l (fun _ e => n (common_le c.off a e))
    (fun i _ e => (w i).1 (common_le c.off a e)) (fun i _ e => (w i).2 (common_le c.off b e))
    edge c.co c.six j sub ag ah (fun i => c.eight (i:=f i) (two i))
    (fun i => other (w i).1) (fun i => other (w i).2)
  apply c.impossible (t:=1) p
  have q := Tri51.rows_three c
  have hd := c.hd;omega
end Tri51.Config

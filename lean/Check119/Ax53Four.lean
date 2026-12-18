import Check119.Ax53Cycle
set_option maxHeartbeats 1000000
namespace Seven53.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem four (c : Case v X Y σ) (r : dim X Y=4)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) : False := by
  let A (p : P50.Perm 6) := univ.filter (fun i => line X Y p ≤ line X Y (σ i))
  let S := A g ∪ A h
  have cap (p) : (A p).card ≤ d-1 := c.axis_cap p _ (fun _ hi => (mem_filter.mp hi).2)
  have small : S.card ≤ (d-1)+(d-1) := (card_union_le _ _).trans (Nat.add_le_add (cap g) (cap h))
  have one (i) (t : P50.rank X Y (σ i)=1) : i ∈ S := by
    rcases c.noThird r a b ne t with e|e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,e.ge⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,e.ge⟩))
  have lower (i) : 2 ≤ P50.rank X Y (σ i) + (if i ∈ S then 1 else 0) := by
    have := c.pos (σ i)
    split
    · omega
    next u =>
      have m : P50.rank X Y (σ i)≠1 := fun e => u (one i e)
      omega
  have total := sum_le_sum (s:=univ) (fun i _ => lower i)
  rw [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,←sum_filter] at total
  simp only [sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] at total
  have hd := c.hd
  let B := univ.filter fun i => i ∉ S ∧ P50.rank X Y (σ i)=2
  have gaps (i) (hi : i ∈ B) : P50.rank X Y (σ i)=2 ∧ (∀ k,g k ≠ σ i k) ∧ (∀ k,h k ≠ σ i k) := by
    obtain ⟨_,n,t⟩ := mem_filter.mp hi
    exact ⟨t,fun _ e => n (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,c.common a e⟩)),
      fun _ e => n (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,c.common b e⟩))⟩
  have key (i) (hi : i ∈ B) : count (L g ⊓ L h ⊓ L (σ i))=2 ∧ (∑ i,P50.rank X Y (σ i)) < 4*d+5 := by
    obtain ⟨t,x,y⟩ := gaps i hi
    obtain ⟨u,w⟩ := axisFee c r a b ne t x y
    by_cases z : count (L g ⊓ L h ⊓ L (σ i))=2
    · rw [if_pos z] at w
      exact ⟨z,w⟩
    rw [if_neg z] at w
    omega
  have bound (i) : 3 ≤ P50.rank X Y (σ i) + (if i ∈ S then 2 else 0) + (if i ∈ B then 1 else 0) := by
    have := c.pos (σ i)
    by_cases si : i ∈ S
    · rw [if_pos si];omega
    have p : P50.rank X Y (σ i)≠1 := fun e => si (one i e)
    rw [if_neg si]
    split
    · omega
    next bi =>
      have t : P50.rank X Y (σ i)≠2 := fun e => bi (mem_filter.mpr ⟨mem_univ _,si,e⟩)
      omega
  have all := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,←sum_filter,←sum_filter] at all
  simp only [sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] at all
  rcases B.eq_empty_or_nonempty with e|⟨i,hi⟩
  · have := c.pairUpper r a b ne
    rw [e,card_empty] at all
    omega
  obtain ⟨_,x,y⟩ := gaps i hi
  obtain ⟨p,w⟩ := key i hi
  obtain ⟨k,rep⟩ := repeatEdge (c.separated a b ne) x y p
  have sub : B ⊆ univ.filter fun l => σ l k=σ i k := by
    intro l hl
    obtain ⟨_,m,n⟩ := gaps l hl
    exact mem_filter.mpr ⟨mem_univ _,rep _ m n (key l hl).1⟩
  have := (card_le_card sub).trans (c.edge k (σ i k))
  omega
end
end Seven53.Case

import Check119.AxisFive53Cost
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000
namespace AxisFive53
open Seven53 P50 P50Perm Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6} {g h l : Perm 6}
open Equiv.Perm
variable {p : P50.Perm 6}
def block (p : P50.Perm 6) (a : Idx p) := univ.filter fun i => idx p i = a

theorem memB {a : Idx p} {i} : i ∈ block p a ↔ idx p i=a := by simp [block]

theorem moved (sep : ∀ i, g i≠h i) (i) : (g⁻¹*h) i ≠ i := by
  intro e
  have eq := congrArg g e
  rw [mul_apply,g.apply_inv_self] at eq
  exact sep i eq.symm

theorem blocks (sep : ∀ i, g i≠h i) (dim : count (L g ⊓ L h)=3) :
    let p := g⁻¹*h
    ∃ a b t : Idx p,a≠b ∧ a≠t ∧ b≠t ∧ (∀ x : Idx p,x=a ∨ x=b ∨ x=t) ∧
    (block p a).card=2 ∧ (block p b).card=2 ∧ (block p t).card=3 := by
  intro p
  have n : Fintype.card (Idx p) = 3 := by
    unfold count at dim
    rw [←joint_range,LinearMap.finrank_range_of_inj (joint_inj g h),finrank_pi] at dim
    exact dim
  let size := fun x => (block p x).card
  have low (x) : 2 ≤ size x := by
    obtain ⟨i,rfl⟩ := idx_surj p x
    have sub : {p i,i} ⊆ block p (idx p i) := by
      simp [Finset.insert_subset_iff,memB,idx_apply]
    have := card_le_card sub
    simpa [size,moved sep i,show p i≠i from moved sep i] using this
  have sum : ∑ x,size x=7 := by
    rw [show (7:ℕ) = (univ : Finset (Fin 7)).card by simp]
    exact (card_eq_sum_card_fiberwise (t:=univ) (f:=idx p) fun _ _ => mem_univ _).symm
  obtain ⟨t,ht⟩ : ∃ x, 3≤size x := by
    by_contra! neg
    have q := sum_le_sum (s:=univ) (fun i _ => show size i≤2 by have := neg i;omega)
    rw [sum_const,card_univ,n,smul_eq_mul] at q
    omega
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (show (univ.erase t).card=2 by simp [n])
  have ne : a≠t ∧ b≠t := by
    have : t ∉ ({a,b} : Finset _) := by rw [←e];simp
    simp only [mem_insert,mem_singleton,not_or] at this
    exact ⟨Ne.symm this.1,Ne.symm this.2⟩
  have all (x : Idx p) : x=a ∨ x=b ∨ x=t := by
    by_cases q : x=t
    · exact Or.inr (.inr q)
    have : x ∈ ({a,b} : Finset _) := by rw [←e];simp [q]
    simp at this
    tauto
  have q := sum_erase_add univ size (mem_univ t)
  rw [e,sum_pair ab,sum] at q
  have := low a
  have := low b
  refine ⟨a,b,t,ab,ne.1,ne.2,all,?_⟩
  change size a=2 ∧ size b=2 ∧ size t=3
  omega

theorem atMost (sep : ∀ i,g i≠h i) (dim : count (L g ⊓ L h)=3)
    (x : Idx (g⁻¹*h)) : (block (g⁻¹*h) x).card≤3 := by
  obtain ⟨a,b,t,_,_,_,all,u,v,w⟩ := blocks sep dim
  rcases all x with rfl|rfl|rfl <;> omega

theorem insideBlock (sep : ∀ i,g i≠h i) {i : Fin 7} {a : Idx (g⁻¹*h)}
    (ca : (block (g⁻¹*h) a).card=2) (ia : idx (g⁻¹*h) i=a)
    (dis : ∀ j,g j≠l j) (edge : l i≠h i) : idx (g⁻¹*h) ((g⁻¹*l) i)≠a := by
  intro e
  have t : (g⁻¹*l) i≠(g⁻¹*h) i := by
    rw [mul_apply,mul_apply]
    exact (g⁻¹).injective.ne edge
  have sub : {(g⁻¹*l) i,(g⁻¹*h) i,i} ⊆ block (g⁻¹*h) a := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,memB,idx_apply,ia,e,and_self]
  have q := card_le_card sub
  simp only [card_insert_of_notMem (show (g⁻¹*l) i ∉ ({(g⁻¹*h) i,i} : Finset _) by
    simpa only [mem_insert,mem_singleton,not_or] using And.intro t (moved dis i)),
    card_pair (moved sep i),ca] at q
  omega

theorem constant {x : Dom} (hx : x ∈ (L g ⊓ L h : Seven53.Sub)) {i j}
    (e : idx (g⁻¹*h) i = idx (g⁻¹*h) j) : x.1 i = x.1 j := by
  rw [←joint_range] at hx
  obtain ⟨f,rfl⟩ := hx
  exact congrArg f e

theorem identify {i j} (e : ∀ x ∈ (L g ⊓ L h : Seven53.Sub),x.1 i = x.1 j) :
    idx (g⁻¹*h) i = idx (g⁻¹*h) j := by
  let f := fun a => if a=idx (g⁻¹*h) j then (1:ℝ) else 0
  have q : f (idx (g⁻¹*h) i) = f (idx (g⁻¹*h) j) :=
    e (joint g h f) (by rw [←joint_range];exact LinearMap.mem_range_self _ _)
  simpa [f] using q

end
end AxisFive53
#print axioms AxisFive53.memB
#print axioms AxisFive53.moved
#print axioms AxisFive53.blocks
#print axioms AxisFive53.atMost
#print axioms AxisFive53.insideBlock
#print axioms AxisFive53.constant
#print axioms AxisFive53.identify

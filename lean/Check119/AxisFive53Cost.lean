import Check119.AxisFive53Base
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000
namespace AxisFive53
open Seven53 P50 P50Perm Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6} {g h l : Perm 6}
theorem common (c : Case v X Y σ) (a : P50.rank X Y g=1) {i} (equal : g i=h i) :
    line X Y g ≤ line X Y h := by
  have nz : diff X Y g i ≠ 0 := sub_ne_zero.mpr (c.off _ _)
  have sub : span ℝ {diff X Y g i} ≤ line X Y g :=
    (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self _))
  rw [←eq_of_le_of_finrank_eq sub ((finrank_span_singleton nz).trans a.symm)]
  apply (span_singleton_le_iff_mem _ _).mpr
  exact subset_span ⟨i,by simp [diff,equal]⟩

theorem axisAway (c : Case v X Y σ) (a : P50.rank X Y g=1)
    (n : ¬ line X Y g ≤ line X Y h) :
    count (L g ⊓ L h) ≤ 3 ∧ dim X Y ≤ P50.rank X Y h + 3 := by
  have sep (i) : g i≠h i := fun e => n (common c a e)
  have small : count (L g ⊓ L h) ≤ 3 := by
    have q : 2*count (L g ⊓ L h) ≤ 7 := (disjoint_formula g h sep).1
    omega
  refine ⟨small,?_⟩
  obtain ⟨_,p,_,_,q,_⟩ := two_bound c g h
  have u := count_dual X Y g
  have w := count_dual X Y h
  omega

theorem highUnique (c : Case v X Y σ) (lo : 5 ≤ dim X Y)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1) : line X Y g = line X Y h := by
  apply eq_of_le_of_finrank_eq _ (a.trans b.symm)
  by_contra n
  have := (axisAway c a n).2
  omega

def free (X Y : Side 6 d) (g : Perm 6) (σ : I → Perm 6) : Finset I :=
  univ.filter fun i => rank X Y (σ i)=2 ∧ ¬ line X Y g ≤ line X Y (σ i)

theorem mem_free (i) : i ∈ free X Y g σ ↔
    rank X Y (σ i)=2 ∧ ¬line X Y g ≤ line X Y (σ i) := by simp [free]

theorem lower (c : Case v X Y σ) (g : Perm 6)
    (only : ∀ i,rank X Y (σ i)=1 → line X Y (σ i)=line X Y g) :
    2*(3*d) ≤ (∑ i,rank X Y (σ i)) + (d-1) ∧
    3*(3*d) ≤ (∑ i,rank X Y (σ i)) + 2*(d-1) + (free X Y g σ).card := by
  let A := univ.filter fun i => line X Y g ≤ line X Y (σ i)
  let B := free X Y g σ
  have cap := c.axis_cap g A (fun i h => (mem_filter.mp h).2)
  have low (i) : 2 ≤ rank X Y (σ i) + (if i ∈ A then 1 else 0) ∧
      3 ≤ rank X Y (σ i) + (if i ∈ A then 2 else 0) + (if i ∈ B then 1 else 0) := by
    have := c.pos (σ i)
    by_cases h : i ∈ A
    · rw [if_pos h,if_pos h];omega
    rw [if_neg h,if_neg h]
    have n : ¬ line X Y g ≤ line X Y (σ i) := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    have z : rank X Y (σ i)≠1 := fun k => n (only i k).ge
    by_cases e : rank X Y (σ i)=2
    · rw [if_pos (show i ∈ B from (mem_free _).mpr ⟨e,n⟩)];omega
    omega
  have u := sum_le_sum (s:=univ) fun i _ => (low i).1
  have w := sum_le_sum (s:=univ) fun i _ => (low i).2
  simp only [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,sum_ite_mem,univ_inter,mul_one] at u w
  unfold B at w
  omega

def pool (g : Perm 6) (σ : I → Perm 6) (S : Finset I) : Seven53.Sub :=
  S.sup fun i => L g ⊓ L (σ i)

omit [Fintype I] in
theorem pool_gen (E : FieldQ) (g : Perm 6) (σ : I → Perm 6) (S : Finset I) :
    Gen E (pool g σ S) := by
  unfold pool
  induction S using Finset.induction_on with
  | empty => rw [sup_empty];exact ⟨∅,Set.empty_subset _,span_empty⟩
  | @insert i S hi ih =>
    rw [sup_insert]
    exact ((L_gen E g).inf (L_gen E (σ i))).sup ih

theorem orth {x z : Dom} (a : x ∈ L g) (b : z ∈ L g) : form x z=0 := by
  apply sub_eq_zero.mpr
  rw [←Equiv.sum_comp g (fun i => x.2 i*z.2 i)]
  exact sum_congr rfl fun i _ => congrArg₂ (· * ·) ((graph g x).mp a i) ((graph g z).mp b i)

theorem row (c : Case v X Y σ) (r : dim X Y=5) (a : rank X Y g=1)
    {i} (hi : i ∈ free X Y g σ) :
    (∀ j,g j ≠ σ i j) ∧ count (L g ⊓ L (σ i))=3 ∧
    L g ⊓ L (σ i) ≤ dual X Y g ⊓ dual X Y (σ i) ∧
    K X Y = dual X Y g ⊔ dual X Y (σ i) := by
  obtain ⟨b,n⟩ := (mem_free _).mp hi
  have small := (axisAway c a n).1
  have x : count (dual X Y g)=6 := by have := count_dual X Y g;omega
  have y : count (dual X Y (σ i))=5 := by have := count_dual X Y (σ i);omega
  obtain ⟨_,u,_,_,z,_⟩ := two_bound c g (σ i)
  have j : count (dual X Y g ⊓ dual X Y (σ i)) = 3 := by omega
  have e : count (L g ⊓ L (σ i)) = 3 := by omega
  have eq := eq_of_le_of_finrank_eq (show dual X Y g ⊓ dual X Y (σ i) ≤ L g ⊓ L (σ i)
    from inf_le_inf inf_le_right inf_le_right) (j.trans e.symm)
  refine ⟨fun j h => n (common c a h),e,eq.ge,Eq.symm ?_⟩
  apply eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
  change count (dual X Y g ⊔ dual X Y (σ i)) = count (K X Y)
  have t : count (K X Y) + dim X Y = 13 := by rw [add_comm];exact dimK X Y c.cx
  have h : count (dual X Y g ⊔ dual X Y (σ i)) + count (dual X Y g ⊓ dual X Y (σ i)) =
    count (dual X Y g) + count (dual X Y (σ i)) := finrank_sup_add_finrank_inf_eq _ _
  omega

theorem paid (c : Case v X Y σ) (r : dim X Y=5) (a : rank X Y g=1)
    (ne : (free X Y g σ).Nonempty) :
    let f := count (pool g σ (free X Y g σ))
    f ≤ 5 ∧ (∑ i,rank X Y (σ i)) < d*5+((6-f)+2*(5-f)) := by
  let S := free X Y g σ
  let F := pool g σ S
  let T := K X Y ⊔ L g
  have h (i) (hi : i ∈ S) : T = L g ⊔ dual X Y (σ i) := by
    have q := (row c r a hi).2.2.2
    unfold T
    rw [q,sup_comm,←sup_assoc,sup_eq_left.mpr (show dual X Y g ≤ L g from inf_le_right)]
  have le : F ≤ dual X Y g :=
    Finset.sup_le fun i hi => (row c r a hi).2.2.1.trans inf_le_left
  have op : F ≤ perp T := by
    apply Finset.sup_le
    intro i hi z hz x hx
    rw [h i hi] at hx
    obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup.mp hx
    rw [form_add_right,orth hz.1 hy,orth hz.2 hw.2,zero_add]
  have sub : T ≤ perp F := fun x hx y hy => (form_comm _ _).trans (op hy _ hx)
  have dt : count T=9 := by
    have t : count (K X Y) + dim X Y = 13 := by rw [add_comm];exact dimK X Y c.cx
    have h' : count T + count (dual X Y g) = count (K X Y) + 7 := by
      rw [←show count (L g) = 7 from dimL g]
      exact finrank_sup_add_finrank_inf_eq _ _
    have := count_dual X Y g
    omega
  have upper := mono sub
  have dims := perp_dim F
  have ed : count (dual X Y g) = 6 := by have := count_dual X Y g;omega
  change count F ≤ 5 ∧ _ < _ + ((6-count F)+2*(5-count F))
  refine ⟨by omega,?_⟩
  obtain ⟨i,hi⟩ := ne
  have pick := (row c r a hi).2.2
  have recov : T ⊓ L (σ i) = dual X Y (σ i) := by
    refine le_antisymm ?_ (le_inf (le_trans inf_le_left le_sup_left) inf_le_right)
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    rw [h i hi] at hx
    obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup.mp hx
    have hy' : y ∈ L (σ i) := by simpa using (L (σ i)).sub_mem hx' hw.2
    exact (dual _ _ _).add_mem (pick.1 ⟨hy,hy'⟩).2 hw
  obtain ⟨E,hE⟩ := Q122.rational_field
  obtain ⟨E₁,_,q₁,u₁⟩ := (pool_gen E g σ S).grow (L_gen E g) le inf_le_right hE
  obtain ⟨E₂,w,q₂,u₂⟩ := (L_gen E₁ g).grow (perp_gen (pool_gen E₁ g σ S)) le_sup_right sub q₁
  have gen : Gen E₂ (K X Y) := by
    rw [pick.2,←recov]
    exact (u₁.mono w).sup (u₂.inf (L_gen E₂ (σ i)))
  apply lt_of_lt_of_le (transfer c gen q₂)
  have eq : count (perp F) = 14-count F := by omega
  unfold count at dt ed eq
  rw [r,ed,dt,eq,dimL,zero_add]
  unfold count F
  omega
end
end AxisFive53
#print axioms AxisFive53.common
#print axioms AxisFive53.axisAway
#print axioms AxisFive53.highUnique
#print axioms AxisFive53.mem_free
#print axioms AxisFive53.lower
#print axioms AxisFive53.pool_gen
#print axioms AxisFive53.orth
#print axioms AxisFive53.row
#print axioms AxisFive53.paid

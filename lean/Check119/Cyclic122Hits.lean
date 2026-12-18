import Check119.Cyclic122Samples
noncomputable section
namespace Cyclic122
open Polynomial Module Finset M122Jac
open scoped Classical
variable {A : Family} {T G : Finset ℝ} {l : ℕ} {p q : Pol}

def wrMap (p q : Pol) (A : Family) : A →ₗ[ℝ] Pol where
  toFun b := wr p q b.val
  map_add' b c := by
    have ad (r : Pol) : dpoly (b+c).val r = dpoly b.val r + dpoly c.val r := by
      ext i;simp
    simp only [wr,ad];ring
  map_smul' t b := by
    have sm (r : Pol) : dpoly (t • b).val r = t • dpoly b.val r := by
      ext i;simp
    simp only [wr,sm,RingHom.id_apply,smul_sub,mul_smul_comm]

theorem ddegree (b : Der) (p : Pol) : (dpoly b p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk;rw [dcoeff,coeff_eq_zero_of_natDegree_lt hk,map_zero]

theorem wr_deg (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l) (b : Der) :
    (wr p q b).natDegree ≤ 2*l := by
  rw [two_mul]
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (Nat.add_le_add dq ((ddegree b _).trans dp)))
    ((natDegree_mul_le ..).trans (Nat.add_le_add dp ((ddegree b _).trans dq))))

theorem common (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l) (nz : four p q ≠ 0)
    (z : ∀ x ∈ T,eval x (four p q)=0) (sub : G ⊆ T)
    (m : ∀ x ∈ G,eval x p=0 ∧ eval x q=0) : T.card+3*G.card ≤ 4*l := by
  simp only [four,mul_ne_zero_iff] at nz
  let R (f : Pol) := T.filter (fun x => eval x f = 0)
  have limit (f : Pol) (n : f ≠ 0) (d : f.natDegree ≤ l) (g : ∀ x ∈ G,eval x f=0) :
      (R f \ G).card + G.card ≤ l := by
    have inside : G ⊆ R f := fun x hx => mem_filter.mpr ⟨sub hx,g x hx⟩
    rw [card_sdiff_add_card_eq_card inside]
    exact (roots_bound n (fun x hx => (mem_filter.mp hx).2)).trans d
  have a := limit p nz.1.1.1 dp (fun x hx => (m x hx).1)
  have b := limit q nz.1.1.2 dq (fun x hx => (m x hx).2)
  have c := limit (p-q) nz.1.2 ((natDegree_sub_le ..).trans (max_le dp dq))
    (fun x hx => by rw [eval_sub,(m x hx).1,(m x hx).2,sub_zero])
  have d := limit (p+q) nz.2 ((natDegree_add_le ..).trans (max_le dp dq))
    (fun x hx => by rw [eval_add,(m x hx).1,(m x hx).2,add_zero])
  have cover : T \ G ⊆ (R p \ G) ∪ ((R q \ G) ∪ ((R (p-q) \ G) ∪ (R (p+q) \ G))) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    simp only [R,mem_union,mem_sdiff,mem_filter,u,v,true_and,not_false_eq_true,and_true]
    exact four_zero.mp (z x u)
  have h := (card_le_card cover).trans (card_union_le ..)
  have k := card_union_le (R q \ G) ((R (p-q) \ G) ∪ (R (p+q) \ G))
  have e := card_union_le (R (p-q) \ G) (R (p+q) \ G)
  rw [card_sdiff_of_subset sub] at h
  omega

theorem hits (preset : Preset A T G) (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l)
    (nz : four p q ≠ 0) (z : ∀ x ∈ T,eval x (four p q)=0) :
    T.card ≤ 2*l+1 ∨ T.card+3*G.card ≤ 4*l := by
  by_cases all : ∀ x ∈ G,eval x p=0 ∧ eval x q=0
  · exact Or.inr (common dp dq nz z preset.1 all)
  let S := G.filter fun x => ¬(eval x p=0 ∧ eval x q=0)
  push Not at all
  have live : S.Nonempty := by
    obtain ⟨x,hx,h⟩ := all
    exact ⟨x,mem_filter.mpr ⟨hx,fun e => h e.1 e.2⟩⟩
  have sub : S ⊆ T := (filter_subset ..).trans preset.1
  refine Or.inl (sample_bound (wrMap p q A) _ (fun b => wr_deg dp dq _) sub live ?_ ?_ ?_)
  · intro f
    obtain ⟨b,h⟩ := preset.2.1 f
    exact ⟨b,fun x hx => h x (mem_filter.mp hx).1⟩
  · intro b x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    by_cases g : x ∈ G
    · have e : eval x p=0 ∧ eval x q=0 := by_contra fun h => v (mem_filter.mpr ⟨g,h⟩)
      change eval x (wr p q b.val)=0
      simp [wr,e.1,e.2]
    exact fixed b.val (z x u) (preset.2.2 x u g b)
  intro b h x hx
  exact move b.val (z x (sub hx)) nz (mem_filter.mp hx).2 h
end Cyclic122
#print axioms Cyclic122.wr_deg
#print axioms Cyclic122.common
#print axioms Cyclic122.hits

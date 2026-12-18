import Check119.Solo51Base
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Solo51
open Dual51
open P50 F51 Iso51 Module Submodule Algebra
noncomputable section
variable {H A B C : Sub} {g h l : Perm 4} {t u : ℕ}
open Finset
variable {I : Type} [Fintype I] {s : I → Perm 4}

omit [Fintype I] in
theorem many (baseH : base ≤ perp H) (co : perp H ≤ H)
    (dg : count (H ⊓ L g)=4) (sz : ∀ i,count (H ⊔ L (s i))=8)
    (ng : ∀ i,¬ L g ≤ H ⊔ L (s i))
    {i j k : I} (di : count (L g ⊓ L (s i))=1) (dj : count (L g ⊓ L (s j))=1)
    (dk : count (L g ⊓ L (s k))=1)
    (eq : (perp H ⊓ L (s i)) ⊔ (perp H ⊓ L (s j)) ⊔ (perp H ⊓ L (s k))=perp H) :
    Fee H 3 := by
  obtain ⟨E,a,c⟩ := charge base_gen (fun E => L_gen E g)
    (le_inf (baseH.trans co) (base_L g)) inf_le_right (show 1 ≤ count base from base_dim.ge) dg (dimL _)
  refine ⟨E,back ?_,c⟩
  rw [←eq]
  exact ((five dg (sz i) (ng i) di a).sup (five dg (sz j) (ng j) dj a)).sup
    (five dg (sz k) (ng k) dk a)

theorem none (size : 5 ≤ Fintype.card I)
    (edge : ∀ a b,(univ.filter fun i => s i a=b).card ≤ 2) (gs : ∀ i a,g a≠s i a)
    (dg : count (H ⊓ L g)=4) (ng : ∀ i,¬ L g ≤ H ⊔ L (s i))
    (e : ∀ i,count (L g ⊓ L (s i))=2) : Fee (H ⊓ L g) 0 := by
  obtain ⟨i,j,k,low⟩ := Axis51.three g s (by omega : 2*2 < Fintype.card I) edge gs e
  have gen (E : FieldQ) (i) : Gen E (L g ⊓ L (s i)) := (L_gen E g).inf (L_gen E _)
  have inc (i) := forced dg (ng i)
  exact charge (fun E => ((gen E i).sup (gen E j)).sup (gen E k)) (fun E => L_gen E g)
    (sup_le (sup_le (inc i) (inc j)) (inc k)) inf_le_right low dg (dimL _)

theorem few (edge : ∀ a b,(univ.filter fun i => s i a=b).card ≤ 2) (gs : ∀ i a,g a≠s i a)
    (dg : count (H ⊓ L g)=4) (ng : ∀ i,¬ L g ≤ H ⊔ L (s i))
    (S : Finset I) (big : 2 < S.card)
    (e : ∀ i ∈ S,count (L g ⊓ L (s i))=2) : Fee (H ⊓ L g) 1 := by
  let f (i : S) := s i.val
  have cap (a b) : (univ.filter fun i => f i a=b).card ≤ 2 := by
    apply le_trans _ (edge a b)
    apply card_le_card_of_injOn (fun i : S => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact Subtype.val_injective.injOn
  have d (i : S) := e i.val i.property
  obtain ⟨i,j,z⟩ := Axis51.two g f (by rw [Fintype.card_coe];exact big : 2 < Fintype.card S)
    cap (fun i => gs i.val) d
  exact price (d i) z (d j) dg (forced dg (ng i.val)) (forced dg (ng j.val))

theorem bound (H : Sub) (g : Perm 4) (s : I → Perm 4) (size : 5 ≤ Fintype.card I)
    (edge : ∀ a b,(univ.filter fun i => s i a=b).card ≤ 2) (gs : ∀ i a,g a≠s i a)
    (co : perp H ≤ H) (dim : count H=6) (baseH : base ≤ perp H)
    (dg : count (H ⊓ L g)=4) (sz : ∀ i,count (H ⊔ L (s i))=8)
    (ng : ∀ i,¬ L g ≤ H ⊔ L (s i))
    (full : ∀ i j k,i≠j → i≠k → j≠k →
      (perp H ⊓ L (s i)) ⊔ (perp H ⊓ L (s j)) ⊔ (perp H ⊓ L (s k))=perp H) :
    ∃ E : FieldQ,Gen E H ∧ trdeg ℚ E ≤ ((3:ℕ):Cardinal) := by
  classical
  let P (i) := count (L g ⊓ L (s i))=1
  by_cases large : 2 < (univ.filter P).card
  · obtain ⟨i,j,k,x,y,z,a,b,c⟩ := two_lt_card_iff.mp large
    exact many baseH co dg sz ng (mem_filter.mp x).2 (mem_filter.mp y).2
      (mem_filter.mp z).2 (full i j k a b c)
  by_cases hit : ∃ i,P i
  · obtain ⟨i,h⟩ := hit
    let S := univ.filter fun j => ¬ P j
    have big : 2 < S.card := by
      have q : (univ.filter P).card+S.card=Fintype.card I :=
        (filter_card_add_filter_neg_card_eq_card P).trans card_univ
      omega
    have a := few edge gs dg ng S big (fun j hj => (cycle (gs j)).resolve_left (mem_filter.mp hj).2)
    exact finish co dim baseH dg (sz i) (ng i) a (by unfold P at h;omega)
  have all (i) := (cycle (gs i)).resolve_left (fun e => hit ⟨i,e⟩)
  have a := none size edge gs dg ng all
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  exact finish co dim baseH dg (sz i) (ng i) a (by rw [all i])

end
end Solo51
#print axioms Solo51.many
#print axioms Solo51.none
#print axioms Solo51.few
#print axioms Solo51.bound

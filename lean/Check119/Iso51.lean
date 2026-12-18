import Check119.Iso51Step
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Iso51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B D M : Sub} {E : FieldQ} {t k : ℕ}

theorem shave (g : Gen E D) (gen : Gen E M) (inc : D ≤ M) (less : count D < count M) :
    ∃ A : Sub, Gen E A ∧ D ≤ A ∧ A ≤ M ∧ count A+1=count M := by
  obtain ⟨B,gb,sum,dis⟩ := g.complement gen inc
  have cb := split_dim sum dis
  obtain ⟨b,m⟩ := gb.basis
  let i : Fin (finrank ℝ B) := ⟨0,by change 0 < count B;omega⟩
  let x := (b i).val
  have nx : x ≠ 0 := fun e => b.ne_zero i (Subtype.ext e)
  have le : span ℝ {x} ≤ B := (span_singleton_le_iff_mem _ _).mpr (b i).property
  obtain ⟨C,gc,u,v⟩ := (line (m i)).complement gb le
  have sc : C ≤ B := by rw [←u];exact le_sup_right
  have dc : D ⊓ C = ⊥ := bot_unique ((inf_le_inf le_rfl sc).trans dis.le)
  refine ⟨D ⊔ C,g.sup gc,le_sup_left,(sup_le_sup le_rfl sc).trans sum.le,?_⟩
  have dim := split_dim u v
  rw [show count (span ℝ {(b i).val})=1 from finrank_span_singleton nx] at dim
  rw [split_dim rfl dc]
  omega

theorem single (g : Gen E D) (inc : D ≤ M) (iso : M ≤ perp M)
    (dk : count D=k) (mk : count M=k+1) (cap : trdeg ℚ E ≤ (t:Cardinal)) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤ ((t+(8-2*k):ℕ):Cardinal) ∧ Gen F M := by
  have := iso_small iso
  have := perp_dim D
  have dp : D ≤ perp D := fun _ hx y hy => iso (inc hx) y (inc hy)
  obtain ⟨F,le,bd,H,_,hm,dh,gh⟩ := step g (perp_gen g) dp le_rfl (by omega)
    iso inc (by omega) cap
  have eq := eq_of_le_of_finrank_eq hm (show count H=count M by omega)
  rw [show count (perp D)-count D-2=8-2*k by omega] at bd
  exact ⟨F,le,bd,eq ▸ gh⟩

theorem double (g : Gen E D) (inc : D ≤ M) (iso : M ≤ perp M)
    (dk : count D=k) (mk : count M=k+2) (cap : trdeg ℚ E ≤ (t:Cardinal)) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤ ((t+(13-4*k):ℕ):Cardinal) ∧ Gen F M := by
  have := iso_small iso
  have := perp_dim D
  have dp : D ≤ perp D := fun _ hx y hy => iso (inc hx) y (inc hy)
  obtain ⟨A,ga,da,ap,dim⟩ := shave g (perp_gen g) dp (by omega)
  obtain ⟨G,le,bd,H,_,hm,dh,gh⟩ := step g ga da ap (by omega) iso inc (by omega) cap
  obtain ⟨F,le',bd',gf⟩ := single gh hm iso dh (by omega) bd
  rw [show t+(count A-count D-2)+(8-2*(count D+1))=t+(13-4*k) by omega] at bd'
  exact ⟨F,le.trans le',bd',gf⟩

end
end Iso51
#print axioms Iso51.shave
#print axioms Iso51.single
#print axioms Iso51.double

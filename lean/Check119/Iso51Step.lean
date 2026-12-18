import Check119.Iso51Norm
import Check119.Iso51Perp
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Iso51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B D M : Sub} {E : FieldQ} {t k : ℕ}

theorem iso_small (iso : M ≤ perp M) : count M ≤ 5 := by
  have := F51.mono iso
  have := perp_dim M
  omega

theorem square_ne (big : 6 ≤ count A) : ∃ x ∈ A, form x x ≠ 0 := by
  by_contra! vanish
  have iso : A ≤ perp A := by
    intro x hx y hy
    have h := vanish (x+y) (A.add_mem hx hy)
    rw [form_add_left,form_add_right,form_add_right,form_comm y x] at h
    linarith only [h,vanish x hx,vanish y hy]
  have := iso_small iso
  omega

theorem square_comp (sum : D ⊔ B = A) (ap : A ≤ perp D) (big : 6 ≤ count A) :
    ∃ y : B, form y.val y.val ≠ 0 := by
  obtain ⟨x,hx,ne⟩ := square_ne big
  rw [←sum] at hx
  obtain ⟨d,hd,b,hb,rfl⟩ := mem_sup.mp hx
  have dp : d ∈ perp D := ap ((show D ≤ A by rw [←sum];exact le_sup_left) hd)
  have bp : b ∈ perp D := ap ((show B ≤ A by rw [←sum];exact le_sup_right) hb)
  rw [form_add_left,form_add_right,form_add_right,form_comm d b,dp d hd,bp d hd] at ne
  exact ⟨⟨b,hb⟩,by simpa using ne⟩

theorem plus (A B : Sub) : count (A ⊔ B)+count (A ⊓ B)=count A+count B :=
  A.finrank_sup_add_finrank_inf_eq B

theorem split_dim (sum : D ⊔ B = A) (dis : D ⊓ B = ⊥) : count A=count D+count B := by
  have h := plus D B
  rwa [sum,dis,show count ⊥ = 0 from finrank_bot ℝ Dom,add_zero] at h

theorem line {y : Dom} (m : y ∈ R E) : Gen E (span ℝ {y}) :=
  ⟨{y},Set.singleton_subset_iff.mpr m,rfl⟩

theorem step (g : Gen E D) (gen : Gen E A) (da : D ≤ A) (ap : A ≤ perp D)
    (big : 6 ≤ count A) (iso : M ≤ perp M) (dm : D ≤ M)
    (room : count (perp D) < count M + (count A-count D))
    (cap : trdeg ℚ E ≤ (t:Cardinal)) :
    ∃ F : FieldQ,E ≤ F ∧ trdeg ℚ F ≤ ((t+((count A-count D)-2):ℕ):Cardinal) ∧
      ∃ H : Sub,D ≤ H ∧ H ≤ M ∧ count H=count D+1 ∧ Gen F H := by
  obtain ⟨B,gb,sum,dis⟩ := g.complement gen da
  have ba : B ≤ A := by rw [←sum];exact le_sup_right
  have cb := split_dim sum dis
  have mp : M ≤ perp D := fun _ hx y hy => iso hx y (dm hy)
  have sup := F51.mono (sup_le mp (ba.trans ap))
  have large : 2 ≤ count B := by
    have := iso_small iso
    have := F51.mono ap
    omega
  have pos : 0 < count (M ⊓ B) := by
    have := plus M B
    omega
  obtain ⟨x,nx⟩ := finrank_pos_iff_exists_ne_zero.mp pos
  let u : B := ⟨x.val,x.property.2⟩
  have nu : u ≠ 0 := fun e => nx (Subtype.ext (congrArg (fun z : B => z.val) e))
  obtain ⟨F,le,bd,y,hy,r,nr,ey⟩ := normalize gb large (square_comp sum ap big)
    u nu (iso x.property.1 _ x.property.1) cap
  have ny : y ≠ 0 := by rw [ey];exact smul_ne_zero nr (fun e => nu (Subtype.ext e))
  have ym : span ℝ {y} ≤ M := (span_singleton_le_iff_mem _ _).mpr
    (by rw [ey];exact M.smul_mem r x.property.1)
  have yb : span ℝ {y} ≤ B := (span_singleton_le_iff_mem _ _).mpr
    (by rw [ey];exact B.smul_mem r u.property)
  have dj : D ⊓ span ℝ {y} = ⊥ := bot_unique ((inf_le_inf le_rfl yb).trans dis.le)
  rw [show count A-count D=count B by omega]
  refine ⟨F,le,bd,_,le_sup_left,sup_le dm ym,?_,(g.mono le).sup (line hy)⟩
  rw [split_dim rfl dj,show count (span ℝ {y})=1 from finrank_span_singleton ny]

end
end Iso51
#print axioms Iso51.inject
#print axioms Iso51.dim_dom
#print axioms Iso51.perp_dim
#print axioms Iso51.perp_gen
#print axioms Iso51.iso_small
#print axioms Iso51.square_ne
#print axioms Iso51.square_comp
#print axioms Iso51.plus
#print axioms Iso51.split_dim
#print axioms Iso51.line
#print axioms Iso51.step

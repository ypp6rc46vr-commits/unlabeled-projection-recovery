import Check119.Spin51Jet
set_option maxHeartbeats 1200000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}


abbrev Sec := Submodule ℝ DualD

def Knows (S : Sec) (A B : F51.Sub) := ∀ x ∈ A, ∀ y ∈ B, jet x y ∈ S

theorem extendR {S : Sec} (s : Knows S A B) (t : Knows S A C) (le : O ≤ B ⊔ C) :
    Knows S A O := by
  intro x hx z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (le hz)
  rw [jet_add]
  exact S.add_mem (s _ hx _ ha) (t _ hx _ hb)

theorem turn {S : Sec} (iso : O ≤ perp O) (ao : A ≤ O) (bo : B ≤ O)
    (s : Knows S A B) : Knows S B A := by
  intro x hx y hy
  rw [skew iso (bo hx) (ao hy)]
  exact S.neg_mem (s _ hy _ hx)

theorem plusVector (ho : H ≤ O) (dim : count H + 1 = count O) :
    ∃ x ∈ O,H ⊔ span ℝ {x}=O := by
  have no : ¬ O ≤ H := fun he => by have := F51.mono he;omega
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp no
  have sub := sup_le ho ((span_singleton_le_iff_mem x O).mpr hx)
  have lt : H < H ⊔ span ℝ {x} := lt_iff_le_not_ge.mpr
    ⟨le_sup_left,fun he => nx (he (mem_sup_right (subset_span (Set.mem_singleton x))))⟩
  have m : count H < count (H ⊔ span ℝ {x}) := finrank_lt_finrank_of_lt lt
  exact ⟨x,hx,eq_of_le_of_finrank_le sub (show count O ≤ count _ by omega)⟩

theorem splitSub (le : J ≤ H) : ∃ W : F51.Sub,J ⊔ W=H ∧ count W + count J = count H := by
  obtain ⟨U,h⟩ := J.exists_isCompl
  have e : J ⊔ (U ⊓ H)=H := by rw [←sup_inf_assoc_of_le U le,h.sup_eq_top,top_inf_eq]
  exact ⟨U ⊓ H,e,by rw [split_dim e (by rw [←inf_assoc,h.inf_eq_bot,bot_inf_eq]),add_comm]⟩

theorem extendBudget (iso : O ≤ perp O) (ho : H ≤ O) (dim : count H + 1 = count O)
    (jh : J ≤ H) (known : ∀ S,Knows S H H → Knows S J O)
    (b : Budget H n) : Budget O (n + (count H - count J)) := by
  obtain ⟨x,hx,e⟩ := plusVector ho dim
  obtain ⟨W,split,wd⟩ := splitSub jh
  obtain ⟨S,fs,s,k⟩ := b
  let f : W →ₗ[ℝ] DualD :=
    { toFun u := jet x u.val
      map_add' a b := jet_add _ _ _
      map_smul' a b := jet_smul _ _ _ }
  let T := S ⊔ LinearMap.range f
  have st : S ≤ T := le_sup_left
  have xh : ∀ y ∈ H,jet x y ∈ T := by
    intro y hy
    rw [←split] at hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
    rw [jet_add]
    exact T.add_mem (st (turn iso (jh.trans ho) le_rfl (known S k) _ hx _ hu))
      (mem_sup_right (show jet x v ∈ LinearMap.range f from ⟨⟨v,hv⟩,rfl⟩))
  have xo : ∀ y ∈ O,jet x y ∈ T := by
    intro y hy
    rw [←e] at hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
    rw [jet_add,jet_smul,jet_self iso hx,smul_zero,add_zero]
    exact xh _ hu
  have so : Knows T (span ℝ {x}) O := by
    intro u hu y hy
    rw [skew iso ((span_singleton_le_iff_mem x O).mpr hx hu) hy]
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    rw [jet_smul,skew iso hy hx]
    exact T.neg_mem (T.smul_mem _ (T.neg_mem (xo _ hy)))
  have os := turn iso ((span_singleton_le_iff_mem x O).mpr hx) le_rfl so
  have hO : Knows T H O := extendR (fun _ a _ b => st (k _ a _ b))
    (fun _ a _ b => os _ (ho a) _ b) e.ge
  refine ⟨T,inferInstance,?_,extendR (turn iso ho le_rfl hO) os e.ge⟩
  have d := S.finrank_sup_add_finrank_inf_eq (LinearMap.range f)
  have l : finrank ℝ (LinearMap.range f) ≤ count W := f.finrank_range_le
  unfold T
  omega

end
end Spin51
#print axioms Spin51.extendR
#print axioms Spin51.turn
#print axioms Spin51.plusVector
#print axioms Spin51.splitSub
#print axioms Spin51.extendBudget

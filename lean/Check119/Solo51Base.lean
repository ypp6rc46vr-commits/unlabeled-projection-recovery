import Check119.Dual51Base
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Solo51
open Dual51
open P50 F51 Iso51 Module Submodule Algebra
noncomputable section
variable {H A B C : Sub} {g h l : Perm 4} {t u : ℕ}
variable {E : FieldQ}

theorem plane (sz : count (H ⊔ L l)=8) : count (perp H ⊓ L l)=2 := by
  have q := perp_dim (H ⊔ L l)
  rw [Small51.meet,Small51.perp_L] at q
  omega

theorem room (dg : count (H ⊓ L g)=4) (ng : ¬ L g ≤ H ⊔ L l) :
    count (perp (H ⊓ L g) ⊓ L l) = 1 + count (L g ⊓ L l) := by
  have eq : (H ⊓ L g) ⊓ L l=L g ⊓ L l :=
    le_antisymm (inf_le_inf inf_le_right le_rfl) (le_inf (forced dg ng) inf_le_right)
  have q := perp_dim ((H ⊓ L g) ⊔ L l)
  rw [Small51.meet,Small51.perp_L] at q
  have u := Low51.mm (H ⊓ L g) (L l)
  rw [eq] at u
  have : count (L l)=5 := dimL _
  omega

theorem five (dg : count (H ⊓ L g)=4) (sz : count (H ⊔ L l)=8)
    (ng : ¬ L g ≤ H ⊔ L l) (e : count (L g ⊓ L l)=1) (a : Gen E (H ⊓ L g)) :
    Gen E (perp H ⊓ L l) := by
  have eq : perp H ⊓ L l = perp (H ⊓ L g) ⊓ L l := by
    apply eq_of_le_of_finrank_eq (inf_le_inf (Small51.anti inf_le_left) le_rfl)
    change count _ = count _
    rw [plane sz,room dg ng,e]
  rw [eq]
  exact (perp_gen a).inf (L_gen E _)

theorem span_pair (dim : count H=6) (dg : count (H ⊓ L g)=4)
    (ng : ¬ L g ≤ H ⊔ L l) :
    count (perp H ⊓ L g)=3 ∧ (perp H ⊓ L g) ⊔ (perp H ⊓ L l)=perp H := by
  have q := perp_dim (H ⊔ L g)
  rw [Small51.meet,Small51.perp_L] at q
  have := Low51.mm H (L g)
  have : count (L g)=5 := dimL _
  have n : ¬ perp H ⊓ L l ≤ L g := by
    intro i
    have k := Small51.anti i
    rw [Small51.perp_L,←Small51.perp_L l,←Small51.meet,Small51.reverse] at k
    exact ng k
  have lt : (perp H ⊓ L g) < (perp H ⊓ L g) ⊔ (perp H ⊓ L l) :=
    lt_of_le_not_ge le_sup_left (fun e => n ((le_sup_right.trans e).trans inf_le_right))
  have step : count (perp H ⊓ L g) < count ((perp H ⊓ L g) ⊔ (perp H ⊓ L l)) :=
    finrank_lt_finrank_of_lt lt
  have := perp_dim H
  refine ⟨by omega,eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_⟩
  change count _ ≤ count _
  omega

theorem back (a : Gen E (perp H)) : Gen E H := by
  simpa only [Small51.reverse] using perp_gen a

theorem finish (co : perp H ≤ H) (dim : count H=6) (baseH : base ≤ perp H)
    (dg : count (H ⊓ L g)=4) (sz : count (H ⊔ L l)=8) (ng : ¬ L g ≤ H ⊔ L l)
    (p : Fee (H ⊓ L g) t) (cap : t + count (L g ⊓ L l) ≤ 2) : Fee H 3 := by
  obtain ⟨E,a,b⟩ := p
  obtain ⟨u,v⟩ := span_pair dim dg ng
  obtain ⟨F,le,f,ag⟩ := (base_gen E).grow a (le_inf baseH (base_L g))
    (inf_le_inf co le_rfl) b
  obtain ⟨G,l',c,al⟩ := (base_gen F).grow ((perp_gen (a.mono le)).inf (L_gen F l))
    (le_inf baseH (base_L l)) (inf_le_inf (Small51.anti inf_le_left) le_rfl) f
  have z : Gen G (perp H) := by rw [←v];exact (ag.mono l').sup al
  refine ⟨G,back z,c.trans (Nat.cast_le.mpr ?_)⟩
  have d := room dg ng
  have i := plane sz
  have w := F51.mono (le_inf (base_L g) (base_L l))
  rw [show count base=1 from base_dim] at w
  unfold count at *
  rw [base_dim,u,dg,i,d]
  omega

end
end Solo51
#print axioms Solo51.plane
#print axioms Solo51.room
#print axioms Solo51.five
#print axioms Solo51.span_pair
#print axioms Solo51.back
#print axioms Solo51.finish

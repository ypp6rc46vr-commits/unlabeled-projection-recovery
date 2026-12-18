import Check119.Dual51Fix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Dual51
open P50 F51 Iso51 Module Submodule Algebra
noncomputable section
variable {H A B C : Sub} {g h l : Perm 4} {t u : ℕ}

theorem opposite (gh : ∀ a,g a≠h a) (gs : ∀ a,g a≠l a) (hs : ∀ a,h a≠l a)
    (j : count (L g ⊓ L h)=2) (d : count (L g ⊓ L l)=1) :
    count (L h ⊓ L l)=2 := by
  rcases cycle hs with e|e
  · have odd := (P50Perm.disjoint_five g h gh).2 j
    have sign {a b : Perm 4} (dis : ∀ i,a i ≠ b i) (dim : count (L a ⊓ L b)=1) :
        Equiv.Perm.sign (a⁻¹*b)=1 := by
      unfold count at dim
      rw [(P50Perm.disjoint_formula a b dis).2,dim]
      decide
    have z := sign gs d
    rw [show g⁻¹*l=(g⁻¹*h)*(h⁻¹*l) by simp [mul_assoc],map_mul,odd,sign hs e,mul_one] at z
    exact absurd z (by decide)
  exact e

theorem mixed (dim : count H=6) (j : count (L g ⊓ L h)=2)
    (dg : count (H ⊓ L g)=4) (dh : count (H ⊓ L h)=4)
    (sz : count (H ⊔ L l)=8) (nh : ¬ L h ≤ H ⊔ L l)
    (d : count (L g ⊓ L l)=1) (p : Fee (H ⊓ L g) 1) : Fee H 1 := by
  obtain ⟨E,a,c⟩ := p
  have le : count ((H ⊓ L g) ⊓ L l) ≤ count (L g ⊓ L l) := F51.mono (inf_le_inf inf_le_right le_rfl)
  have : count (L l)=5 := dimL _
  have := Low51.mm (H ⊓ L g) (L l)
  have eq : (H ⊓ L g) ⊔ L l=H ⊔ L l :=
    eq_of_le_of_finrank_le (sup_le_sup inf_le_left le_rfl)
      (show count (H ⊔ L l) ≤ count ((H ⊓ L g) ⊔ L l) by omega)
  have f := Low51.fixed (dimL h) dh inf_le_right (inf_le_left.trans le_sup_left) nh
  rw [←eq] at f
  have u : Gen E (H ⊓ L h) := by rw [f];exact (L_gen E h).inf (a.sup (L_gen E l))
  exact ⟨E,unite dim j dg dh ▸ a.sup u,c⟩

theorem bound (H : Sub) (g h : Perm 4) (s : Fin 3 → Perm 4)
    (gh : ∀ a,g a ≠ h a) (gs : ∀ i a,g a ≠ s i a) (hs : ∀ i a,h a ≠ s i a)
    (edge : ∀ a b,∃ i,s i a ≠ b) (co : perp H ≤ H) (dim : count H=6)
    (j : count (L g ⊓ L h)=2) (sub : L g ⊓ L h ≤ H)
    (dg : count (H ⊓ L g)=4) (dh : count (H ⊓ L h)=4)
    (sz : ∀ i,count (H ⊔ L (s i))=8)
    (ng : ∀ i,¬ L g ≤ H ⊔ L (s i)) (nh : ∀ i,¬ L h ≤ H ⊔ L (s i)) :
    ∃ E : FieldQ, Gen E H ∧ trdeg ℚ E ≤ ((1:ℕ):Cardinal) := by
  by_cases a : ∀ i,count (L g ⊓ L (s i))=2
  · exact bill co dim j dg dh (solved gh gs hs edge j sub dg ng a)
  obtain ⟨i,e⟩ := not_forall.mp a
  have d := (cycle (gs i)).resolve_right e
  by_cases b : ∀ i,count (L g ⊓ L (s i))=1
  · rw [inf_comm] at j sub
    exact bill co dim j dh dg (solved (fun a => (gh a).symm) hs gs edge j sub dh nh
      (fun i => opposite gh (gs i) (hs i) (by rwa [inf_comm]) (b i)))
  obtain ⟨u,n⟩ := not_forall.mp b
  have f := (cycle (gs u)).resolve_left n
  exact mixed dim j dg dh (sz i) (nh i) d
    (price f (joint (gs u) f (hs u) gh) j dg (forced dg (ng u)) (le_inf sub inf_le_left))

end
end Dual51
#print axioms Dual51.opposite
#print axioms Dual51.mixed
#print axioms Dual51.bound

import Check119.Dual51Base
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace Dual51
open P50 F51 Iso51 Module Submodule Algebra
noncomputable section
variable {H A B C : Sub} {g h l : Perm 4} {t u : ℕ}
variable {s : Fin 3 → Perm 4}

theorem solved (gh : ∀ a,g a ≠ h a) (gs : ∀ i a,g a ≠ s i a) (hs : ∀ i a,h a ≠ s i a)
    (edge : ∀ a b,∃ i,s i a ≠ b) (j : count (L g ⊓ L h)=2) (sub : L g ⊓ L h ≤ H)
    (dg : count (H ⊓ L g)=4) (ng : ∀ i,¬ L g ≤ H ⊔ L (s i))
    (all : ∀ i,count (L g ⊓ L (s i))=2) (E : FieldQ) : Gen E (H ⊓ L g) := by
  obtain ⟨A,a,x⟩ := Axis51.jointFlag gh j
  obtain ⟨B,b,y⟩ := Axis51.jointFlag (gs 0) (all 0)
  obtain ⟨i,k,_,e⟩ := Finset.card_eq_two.mp b
  obtain ⟨u,ne⟩ := edge i (g k)
  obtain ⟨C,c,z⟩ := Axis51.jointFlag (gs u) (all u)
  have diff (v) (D : Axis51.Block) (m : emb g (Axis51.flag D) ∈ L (s v)) : A ≠ D := by
    rintro rfl
    obtain ⟨p,q,_,f⟩ := Finset.card_eq_two.mp a
    exact hs v p ((Axis51.forces gh x.2 f).trans (Axis51.forces (gs v) m f).symm)
  have bc : B ≠ C := by rintro rfl;exact ne (Axis51.forces (gs u) z.2 e)
  let V := (L g ⊓ L h) ⊔ (L g ⊓ L (s 0)) ⊔ (L g ⊓ L (s u))
  have lb : 4 ≤ count V :=
    Axis51.dim4 g a b c (diff 0 _ y.2) (diff u _ z.2) bc V
      (mem_sup_left (mem_sup_left ⟨(graph g _).mpr fun _ => rfl,(graph h _).mpr fun _ => rfl⟩))
      (mem_sup_left (mem_sup_left x)) (mem_sup_left (mem_sup_right y)) (mem_sup_right z)
  have le : V ≤ H ⊓ L g := sup_le
    (sup_le (le_inf sub inf_le_left) (forced dg (ng 0))) (forced dg (ng u))
  rw [←eq_of_le_of_finrank_le le (dg.le.trans lb)]
  exact (((L_gen E g).inf (L_gen E h)).sup ((L_gen E g).inf (L_gen E (s 0)))).sup
    ((L_gen E g).inf (L_gen E (s u)))

theorem unite (dim : count H=6) (j : count (L g ⊓ L h)=2)
    (dg : count (H ⊓ L g)=4) (dh : count (H ⊓ L h)=4) :
    (H ⊓ L g) ⊔ (H ⊓ L h) = H := by
  have l := F51.mono (inf_le_inf (show H ⊓ L g ≤ L g from inf_le_right)
    (show H ⊓ L h ≤ L h from inf_le_right))
  have := Low51.mm (H ⊓ L g) (H ⊓ L h)
  apply eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  change count _ ≤ count _
  omega

theorem bill (co : perp H ≤ H) (dim : count H=6) (j : count (L g ⊓ L h)=2)
    (dg : count (H ⊓ L g)=4) (dh : count (H ⊓ L h)=4)
    (gen : ∀ E, Gen E (H ⊓ L g)) : Fee H 1 := by
  have eq := unite dim j dg dh
  have cover : (H ⊓ L g) ⊔ L h = H ⊔ L h := by
    apply le_antisymm (sup_le_sup inf_le_left le_rfl)
    apply sup_le _ le_sup_right
    exact eq.ge.trans (sup_le le_sup_left (inf_le_right.trans le_sup_right))
  have mg (E) : Gen E (perp H ⊓ L h) := by
    rw [←Small51.perp_L h,←Small51.meet,←cover]
    exact perp_gen ((gen E).sup (L_gen E h))
  have d : 3 ≤ count (perp H ⊓ L h) := by
    have q := perp_dim (H ⊔ L h)
    rw [Small51.meet,Small51.perp_L] at q
    have := Low51.mm H (L h)
    have : count (L h)=5 := dimL _
    omega
  obtain ⟨E,u,f⟩ := charge mg (fun E => L_gen E h) (inf_le_inf co le_rfl)
    inf_le_right d dh (dimL h)
  exact ⟨E,eq ▸ (gen E).sup u,f⟩

end
end Dual51
#print axioms Dual51.solved
#print axioms Dual51.unite
#print axioms Dual51.bill

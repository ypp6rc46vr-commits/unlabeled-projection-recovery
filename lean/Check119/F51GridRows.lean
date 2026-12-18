import Check119.F51GridAxis
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000
namespace F51Grid
open P50 F51 Module Submodule Finset
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} {X Y : Side 4 d}
  {σ : I → P50.Perm 4} {u : Data}

def plane (u : Data) (a : Fin 3) : Sub := base ⊔ span ℝ (u '' {k | k≠a})

theorem plane_dim (c : Case v X Y σ) (r : dim X Y=5)
    (sp : base ⊔ span ℝ (Set.range u) = K X Y) (a) : 3 ≤ finrank ℝ (plane u a) := by
  have le : K X Y ≤ plane u a ⊔ span ℝ {u a} := by
    rw [←sp]
    apply sup_le (le_trans (show base ≤ plane u a from le_sup_left) le_sup_left)
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    by_cases e : k=a
    · rw [e]
      exact (le_sup_right : span ℝ {u a} ≤ plane u a ⊔ _) (subset_span (Set.mem_singleton _))
    have mem : u k ∈ plane u a :=
      (le_sup_right : span ℝ (u '' {l | l≠a}) ≤ base ⊔ _)
        (subset_span (Set.mem_image_of_mem u e))
    exact (le_sup_left : plane u a ≤ _ ⊔ span ℝ {u a}) mem
  have q := finrank_mono le
  rw [dim_four c r] at q
  have z : finrank ℝ (span ℝ {u a}) ≤ 1 := by
    simpa using (finrank_span_le_card (R:=ℝ) ({u a} : Set Dom))
  have t := finrank_sup_add_finrank_inf_eq (plane u a) (span ℝ {u a})
  have up := q.trans ((Nat.le_add_right _ _).trans_eq t)
  omega

theorem plane_le (p : P50.Perm 4) {w : F51Cube.Point}
    (par : F51Cube.Parallel (left u) (right u) p w) {a}
    (coord : ∀ k,k≠a → w k=0) : plane u a ≤ L p := by
  apply sup_le (base_L p)
  apply span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  apply (graph _ _).mpr
  intro i
  obtain ⟨t,e⟩ := par i
  have z : (u k).1 i - (u k).2 (p i) = t * w k := congrFun e k
  rw [coord k hk,mul_zero] at z
  exact sub_eq_zero.mp z

theorem rows (c : Case v X Y σ) (r : dim X Y=5)
    (no : ∀ g : P50.Perm 4, P50.rank X Y g≠1)
    (sp : base ⊔ span ℝ (Set.range u) = K X Y)
    (g : F51Cube.Grid (left u) (right u)) {a} (many : 3 ≤ (F51Cube.vals (left u) a).card) :
    (univ.filter fun i => P50.rank X Y (σ i)=2).card ≤ 2*(d-1) := by
  obtain ⟨i,j,_,_,_,q⟩ := F51Cube.cube g (distinct c r no sp) many
  let S := univ.filter fun l => P50.rank X Y (σ l)=2
  let P := fun l => σ l i=j
  have fixed : (S.filter P).card ≤ d-1 :=
    (card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)).trans (c.edge i j)
  have alt : (S.filter fun l => ¬P l).card ≤ d-1 := by
    apply P50.shared σ c.edge (plane u a) (plane_dim c r sp a)
    intro l hl
    obtain ⟨ls,n⟩ := mem_filter.mp hl
    obtain ⟨w,nw,par⟩ := parallel c r no sp (σ l) (mem_filter.mp ls).2
    obtain ⟨b,y,z⟩ := q _ w nw par
    have e : b=a := by_contra fun ne => n (z ne)
    rw [←e]
    exact plane_le _ par y
  change S.card ≤ _
  rw [←filter_card_add_filter_neg_card_eq_card (s:=S) P]
  omega

end
end F51Grid
#print axioms F51Grid.plane_dim
#print axioms F51Grid.plane_le
#print axioms F51Grid.rows

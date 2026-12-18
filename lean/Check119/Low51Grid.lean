import Check119.Low51Param
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
namespace Low51.Grid
open P50 F51 F51Grid Module Submodule Finset
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} {X Y : Side 4 d}
  {σ : I → P50.Perm 4} {u : Data}

theorem dim_four (c : Config v X Y σ) (r : dim X Y=5) :
    finrank ℝ (K X Y) = 4 := by have := dimK X Y c.cx;omega

theorem distinct (c : Config v X Y σ) (r : dim X Y=5)
    (no : ∀ g : P50.Perm 4, P50.rank X Y g≠1)
    (sp : base ⊔ span ℝ (Set.range u) = K X Y) : ¬Same (left u) (right u) := by
  rintro ⟨p,h⟩
  have inc : K X Y ≤ L p := by
    rw [←sp]
    apply sup_le (base_L p)
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (graph p _).mpr (fun j => congrFun (h j) k)
  have t := intersect X Y p
  rw [inf_eq_left.mpr inc,dim_four c r] at t
  exact no p (by omega)

theorem parallel (c : Config v X Y σ) (r : dim X Y=5)
    (no : ∀ g : P50.Perm 4, P50.rank X Y g≠1)
    (sp : base ⊔ span ℝ (Set.range u) = K X Y) (p : P50.Perm 4)
    (two : P50.rank X Y p=2) :
    ∃ w : F51Cube.Point, w ≠ 0 ∧ F51Cube.Parallel (left u) (right u) p w := by
  have t := intersect X Y p
  have q := slice (K X Y) (gap p)
  rw [gap_ker,dim_four c r] at q
  let Z := (K X Y).map (gap p)
  have hZ : finrank ℝ Z=1 := by unfold Z;omega
  obtain ⟨z,hz⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank ℝ Z by omega)
  have nz : z.val ≠ 0 := fun e => hz (Subtype.ext e)
  have le : span ℝ {z.val} ≤ Z := (span_singleton_le_iff_mem _ _).mpr z.property
  have eq := eq_of_le_of_finrank_eq le ((finrank_span_singleton nz).trans hZ.symm)
  have e (k) : ∃ t : ℝ, t • z.val = gap p (u k) := by
    apply mem_span_singleton.mp
    rw [eq]
    exact ⟨_,inside sp k,rfl⟩
  choose w hw using e
  have calc' (k i) : w k * z.val i = left u i k - right u (p i) k := congrFun (hw k) i
  refine ⟨w,?_,fun i => ⟨z.val i,funext fun k => ?_⟩⟩
  · intro zero
    apply distinct c r no sp
    refine ⟨p,fun i => funext fun k => sub_eq_zero.mp ?_⟩
    rw [←calc',zero,Pi.zero_apply,zero_mul]
  change left u i k - right u (p i) k = z.val i * w k
  rw [←calc',mul_comm]

theorem plane_dim (c : Config v X Y σ) (r : dim X Y=5)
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

theorem rows (c : Config v X Y σ) (r : dim X Y=5)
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

theorem split (c : Config v X Y σ) (r : dim X Y=5)
    (no : ∀ p : P50.Perm 4, P50.rank X Y p≠1) (u : Data)
    (sp : base ⊔ span ℝ (Set.range u) = K X Y) (g : F51Cube.Grid (left u) (right u)) :
    (univ.filter fun i => P50.rank X Y (σ i)=2).card ≤ 2*(d-1) ∨
    ∀ E : FieldQ, Gen E (K X Y) := by
  by_cases h : ∀ a, (F51Cube.vals (left u) a).card ≤ 2
  · exact Or.inr (generate sp g h)
  push Not at h
  obtain ⟨a,ha⟩ := h
  exact Or.inl (rows c r no sp g ha)

end
end Low51.Grid

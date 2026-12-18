import Check119.F51GridRows
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000
namespace F51Grid
open P50 F51 Module Submodule Finset
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} {X Y : Side 4 d}
  {σ : I → P50.Perm 4} {u : Data}

theorem code (E : FieldQ) (S : Finset ℝ) (lo : S.Nonempty) (sm : S.card ≤ 2) :
    ∃ a b : ℝ, b≠0 ∧ ∀ x ∈ S, b⁻¹ * (x-a) ∈ E := by
  obtain ⟨a,ha⟩ := lo
  by_cases h : ∃ x ∈ S,x≠a
  · obtain ⟨m,hm,ne⟩ := h
    refine ⟨a,m-a,sub_ne_zero.mpr ne,fun x hx => ?_⟩
    by_cases eq : x=a
    · rw [eq,sub_self,mul_zero];exact E.zero_mem
    rw [F51Cube.other sm ha hx hm eq ne,inv_mul_cancel₀ (sub_ne_zero.mpr ne)]
    exact E.one_mem
  push Not at h
  refine ⟨a,1,one_ne_zero,fun x hx => ?_⟩
  rw [h x hx,sub_self,mul_zero]
  exact E.zero_mem

theorem generate (sp : base ⊔ span ℝ (Set.range u) = K X Y)
    (g : F51Cube.Grid (left u) (right u))
    (small : ∀ a, (F51Cube.vals (left u) a).card ≤ 2) (E : FieldQ) : Gen E (K X Y) := by
  let S := {x : Dom | x ∈ K X Y ∧ x ∈ R E}
  have dK : F51.diag ∈ K X Y := by
    rw [←sp]
    exact (le_sup_left : base ≤ _ ⊔ span ℝ (Set.range u)) (subset_span (Set.mem_singleton _))
  have diagS : F51.diag ∈ span ℝ S := subset_span
    (show F51.diag ∈ S from ⟨dK,fun _ => ⟨E.one_mem,E.one_mem⟩⟩)
  refine ⟨S,fun _ hx => hx.2,le_antisymm (span_le.mpr (fun _ hx => hx.1)) ?_⟩
  rw [←sp]
  apply sup_le ((span_singleton_le_iff_mem _ _).mpr diagS)
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  have mem (i : Fin 5) : (u k).1 i ∈ F51Cube.vals (left u) k :=
    mem_image_of_mem _ (mem_univ i)
  obtain ⟨a,b,ne,h⟩ := code E _ ⟨_,mem 0⟩ (small k)
  let w := b⁻¹ • (u k - a • F51.diag)
  have wk : w ∈ K X Y := (K X Y).smul_mem _
    ((K X Y).sub_mem (inside sp k) ((K X Y).smul_mem _ dK))
  have wr : w ∈ R E := by
    intro i
    have v := h _ (mem i)
    have z := h _ (g.in_vals k i)
    change b⁻¹ * ((u k).1 i - a * 1) ∈ E ∧ b⁻¹ * ((u k).2 i - a * 1) ∈ E
    rw [mul_one]
    exact ⟨v,z⟩
  have ws : w ∈ span ℝ S := subset_span (show w ∈ S from ⟨wk,wr⟩)
  have e : u k = b • w + a • F51.diag := by
    unfold w
    rw [smul_smul,mul_inv_cancel₀ ne,one_smul,sub_add_cancel]
  rw [e]
  exact (span ℝ S).add_mem ((span ℝ S).smul_mem _ ws) ((span ℝ S).smul_mem _ diagS)

theorem split (c : Case v X Y σ) (r : dim X Y=5)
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
end F51Grid
#print axioms F51Grid.code
#print axioms F51Grid.generate
#print axioms F51Grid.split

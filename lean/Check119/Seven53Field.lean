import Check119.P50Initial
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
namespace Seven53
open P50 Module Submodule Set
noncomputable section
abbrev Dom := Pair 6
abbrev Sub := Submodule ℝ Dom
abbrev FieldQ := IntermediateField ℚ ℝ
variable {E F : FieldQ} {A B C : Sub}

def R (E : FieldQ) : Submodule E Dom where
  carrier := {x | ∀ j,x.1 j ∈ E ∧ x.2 j ∈ E}
  zero_mem' := fun _ => ⟨E.zero_mem,E.zero_mem⟩
  add_mem' := fun hx hy j => ⟨E.add_mem (hx j).1 (hy j).1,E.add_mem (hx j).2 (hy j).2⟩
  smul_mem' := fun a _ hx j => ⟨E.mul_mem a.property (hx j).1,E.mul_mem a.property (hx j).2⟩

def read (E : FieldQ) : R E →ₗ[E] ((Fin 7 → E) × (Fin 7 → E)) where
  toFun x := (fun i => ⟨x.val.1 i,(x.property i).1⟩,fun i => ⟨x.val.2 i,(x.property i).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_inj (E : FieldQ) : Function.Injective (read E) := by
  intro x y e
  apply Subtype.ext
  exact Prod.ext (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst e) i))
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd e) i))

instance (E : FieldQ) : FiniteDimensional E (R E) :=
  Module.Finite.of_injective _ (read_inj E)

def Gen (E : FieldQ) (A : Sub) := ∃ S : Set Dom,S ⊆ R E ∧ span ℝ S=A

theorem R_top (E : FieldQ) : realify (R E) = ⊤ := by
  apply top_unique
  intro x _
  let e := fun j => (Pi.single j (1:ℝ) : Coef 6)
  have mem (i j : Fin 7) : e i j ∈ E := by
    simp only [e,Pi.single_apply];split
    · exact E.one_mem
    exact E.zero_mem
  have add (i) : (x.1 i • (e i, (0:Coef 6)) + x.2 i • ((0:Coef 6),e i)) ∈ realify (R E) := by
    apply add_mem
    · exact (realify (R E)).smul_mem _ (subset_span (show (e i,0) ∈ R E from fun j => ⟨mem _ _,E.zero_mem⟩))
    exact (realify (R E)).smul_mem _ (subset_span (show (0,e i) ∈ R E from fun j => ⟨E.zero_mem,mem _ _⟩))
  have eq : (∑ i,x.1 i • (e i, (0:Coef 6)) + ∑ i,x.2 i • ((0:Coef 6),e i)) = x := by
    ext j <;> simp [e,Pi.single_apply,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum]
  rw [←eq,←Finset.sum_add_distrib]
  exact sum_mem fun i _ => add i

theorem good (E : FieldQ) : finrank E (R E) ≤ finrank ℝ (realify (R E)) := by
  rw [R_top,finrank_top]
  simpa [Dom,Pair,Coef,finrank_prod] using LinearMap.finrank_le_finrank_of_injective (read_inj E)

namespace Gen
theorem rep (a : Gen E A) : ∃ D : Submodule E Dom,D ≤ R E ∧ realify D=A := by
  obtain ⟨S,h,e⟩ := a
  exact ⟨span E S,span_le.mpr h,(span_span_of_tower E ℝ S).trans e⟩

theorem mono (a : Gen E A) (le : E ≤ F) : Gen F A := by
  obtain ⟨S,h,e⟩ := a
  exact ⟨S,fun x hx j => ⟨le (h hx j).1,le (h hx j).2⟩,e⟩

theorem sup (a : Gen E A) (b : Gen E B) : Gen E (A ⊔ B) := by
  obtain ⟨S,h,rfl⟩ := a
  obtain ⟨T,k,rfl⟩ := b
  exact ⟨S ∪ T,union_subset h k,span_union _ _⟩

theorem inf (a : Gen E A) (b : Gen E B) : Gen E (A ⊓ B) := by
  obtain ⟨S,h,rfl⟩ := a.rep
  obtain ⟨T,k,rfl⟩ := b.rep
  exact ⟨↑(S ⊓ T : Submodule E Dom),show S ⊓ T ≤ R E from inf_le_left.trans h,
    meet (good E) h k⟩
end Gen
end
end Seven53

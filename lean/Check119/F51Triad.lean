import Check119.F51Thin
namespace F51
open P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem pick {A B C : Sub} (t : ¬ (A ⊓ B) ≤ C) :
    ∃ u,u ∈ A ∧ u ∈ B ∧ u ∉ C := by
  obtain ⟨u,hu,no⟩ := Set.not_subset.mp (show ¬((A ⊓ B : Sub) : Set Dom) ⊆ C from t)
  exact ⟨u,hu.1,hu.2,no⟩

theorem bigger {A B : Sub} {x : Dom} (le : A ≤ B) (hx : x ∈ B) (no : x ∉ A) :
    count A < count B := finrank_lt_finrank_of_lt (lt_of_le_not_ge le (fun h => no (h hx)))

theorem triad (A B C H : Sub) (a : base ≤ A) (b : base ≤ B) (c : base ≤ C)
    (ah : A ≤ H) (bh : B ≤ H) 
    (ab : count (A ⊓ B)=2) (bc : count (B ⊓ C)=2) (ac : count (A ⊓ C)=2)
    (t : ¬ A ⊓ B ≤ C) (k : count H = 4) :
    ∃ u : Fin 3 → Dom,base ⊔ span ℝ (Set.range u)=H ∧
      (∀ j : Fin 3,j≠0 → u j ∈ A) ∧ (∀ j : Fin 3,j≠1 → u j ∈ B) ∧ (∀ j : Fin 3,j≠2 → u j ∈ C) := by
  have alt : ∀ D : Sub,count D=2 → D ≤ A → D ≤ B → D ≤ C → False := by
    intro D d da db dc
    exact t ((eq_of_le_of_finrank_eq (le_inf da db) (d.trans ab.symm)).ge.trans dc)
  obtain ⟨x,xB,xC,xA⟩ := pick (fun e => alt _ bc e inf_le_left inf_le_right)
  obtain ⟨y,yA,yC,yB⟩ := pick (fun e => alt _ ac inf_le_left e inf_le_right)
  obtain ⟨z,zA,zB,zC⟩ := pick t
  let u : Fin 3 → Dom := ![x,y,z]
  refine ⟨u,?_,by intro j;fin_cases j <;> simp [u,yA,zA],
    by intro j;fin_cases j <;> simp [u,xB,zB],by intro j;fin_cases j <;> simp [u,xC,yC]⟩
  let D := base ⊔ span ℝ (Set.range u)
  have emb (i) : u i ∈ D := (show span ℝ (Set.range u) ≤ D from le_sup_right) (subset_span (Set.mem_range_self i))
  have sub : D ≤ H := by
    refine sup_le (a.trans ah) (span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩;fin_cases j
    · exact bh xB
    · exact ah yA
    exact ah zA
  let U := D ⊓ A
  let V := U ⊓ B
  have vb : base ≤ V := le_inf (le_inf le_sup_left a) b
  have e := bigger (x:=z) vb ⟨⟨emb 2,zA⟩,zB⟩ (fun h => zC (c h))
  have f := bigger (x:=y) (show V ≤ U from inf_le_left) ⟨emb 1,yA⟩ (fun h => yB h.2)
  have g := bigger (x:=x) (show U ≤ D from inf_le_left) (emb 0) (fun h => xA h.2)
  have base1 : count base = 1 := base_dim
  exact eq_of_le_of_finrank_le sub (show count H ≤ count D by omega)
end F51

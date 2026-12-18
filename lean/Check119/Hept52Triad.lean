import Check119.Hept52Reduce
namespace Hept52
open P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}

theorem pick {A B C : Sub} (t : ¬ (A ⊓ B) ≤ C) :
    ∃ u,u ∈ A ∧ u ∈ B ∧ u ∉ C := by
  obtain ⟨u,hu,no⟩ := Set.not_subset.mp (show ¬((A ⊓ B : Sub) : Set Dom) ⊆ C from t)
  exact ⟨u,hu.1,hu.2,no⟩

theorem bigger {A B : Sub} {x : Dom} (le : A ≤ B) (hx : x ∈ B) (no : x ∉ A) :
    count A < count B := finrank_lt_finrank_of_lt (lt_of_le_not_ge le (fun h => no (h hx)))

theorem triad (A B C H : Sub) (J : Sub) (a : J ≤ A) (b : J ≤ B) (c : J ≤ C) (dj : count J=3)
    (ah : A ≤ H) (bh : B ≤ H) 
    (ab : count (A ⊓ B)=4) (bc : count (B ⊓ C)=4) (ac : count (A ⊓ C)=4)
    (t : ¬ A ⊓ B ≤ C) (k : count H = 6) :
    ∃ u : Fin 3 → Dom,J ⊔ span ℝ (Set.range u)=H ∧
      (∀ j : Fin 3,j≠0 → u j ∈ A) ∧ (∀ j : Fin 3,j≠1 → u j ∈ B) ∧ (∀ j : Fin 3,j≠2 → u j ∈ C) := by
  have alt : ∀ D : Sub,count D=4 → D ≤ A → D ≤ B → D ≤ C → False := by
    intro D d da db dc
    exact t ((eq_of_le_of_finrank_eq (le_inf da db) (d.trans ab.symm)).ge.trans dc)
  obtain ⟨x,xB,xC,xA⟩ := pick (fun e => alt _ bc e inf_le_left inf_le_right)
  obtain ⟨y,yA,yC,yB⟩ := pick (fun e => alt _ ac inf_le_left e inf_le_right)
  obtain ⟨z,zA,zB,zC⟩ := pick t
  let u : Fin 3 → Dom := ![x,y,z]
  refine ⟨u,?_,by intro j;fin_cases j <;> simp [u,yA,zA],
    by intro j;fin_cases j <;> simp [u,xB,zB],by intro j;fin_cases j <;> simp [u,xC,yC]⟩
  let D := J ⊔ span ℝ (Set.range u)
  have emb (i) : u i ∈ D := (show span ℝ (Set.range u) ≤ D from le_sup_right) (subset_span (Set.mem_range_self i))
  have sub : D ≤ H := by
    refine sup_le (a.trans ah) (span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩;fin_cases j
    · exact bh xB
    · exact ah yA
    exact ah zA
  let U := D ⊓ A
  let V := U ⊓ B
  have vb : J ≤ V := le_inf (le_inf le_sup_left a) b
  have e := bigger (x:=z) vb ⟨⟨emb 2,zA⟩,zB⟩ (fun h => zC (c h))
  have f := bigger (x:=y) (show V ≤ U from inf_le_left) ⟨emb 1,yA⟩ (fun h => yB h.2)
  have g := bigger (x:=x) (show U ≤ D from inf_le_left) (emb 0) (fun h => xA h.2)
  exact eq_of_le_of_finrank_le sub (show count H ≤ count D by omega)

theorem mm (A B : Sub) : count (A ⊔ B) + count (A ⊓ B) = count A + count B :=
  A.finrank_sup_add_finrank_inf_eq B

theorem three_of_ne {A B H : Sub} (ah : A ≤ H) (bh : B ≤ H) (a : count A=5) (b : count B=5)
    (k : count H=6) (ne : A≠B) : count (A ⊓ B)=4 := by
  have p := mm A B
  have q := mono (sup_le ah bh)
  have t : count A < count (A ⊔ B) := finrank_lt_finrank_of_lt
    (lt_of_le_not_ge le_sup_left (fun e => ne (eq_of_le_of_finrank_eq (le_sup_right.trans e) (b.trans a.symm)).symm))
  omega

theorem independent {A B C H : Sub} (ah : A ≤ H) (bh : B ≤ H) (ch : C ≤ H)
    (a : count A=5) (b : count B=5) (c : count C=5)
    (k : count H=6) (ne : A≠B) (t : ¬A ⊓ B ≤ C) :
    ∃ (J : Sub) (u : Fin 3 → Dom),count J=3 ∧ J ⊔ span ℝ (Set.range u)=H ∧
      J ≤ A ∧ J ≤ B ∧ J ≤ C ∧
      (∀ j : Fin 3,j≠0 → u j ∈ A) ∧ (∀ j : Fin 3,j≠1 → u j ∈ B) ∧ (∀ j : Fin 3,j≠2 → u j ∈ C) := by
  have ab := three_of_ne ah bh a b k ne
  have ac := three_of_ne ah ch a c k (fun h => t (inf_le_left.trans h.le))
  have bc := three_of_ne bh ch b c k (fun h => t (inf_le_right.trans h.le))
  let J := A ⊓ B ⊓ C
  have ja : J ≤ A := inf_le_left.trans inf_le_left
  have jb : J ≤ B := inf_le_left.trans inf_le_right
  have jc : J ≤ C := inf_le_right
  have dj : count J=3 := by
    have q := mono (sup_le (inf_le_left.trans (show A ≤ H from ah) : A ⊓ B ≤ H) ch)
    have w := mm (A ⊓ B) C
    have h : count J < count (A ⊓ B) := finrank_lt_finrank_of_lt
      (lt_of_le_not_ge inf_le_left (fun f=>t (f.trans inf_le_right)))
    unfold J at *
    omega
  obtain ⟨u,sp,x,y,z⟩ := triad A B C H J ja jb jc dj ah bh ab bc ac t k
  exact ⟨J,u,dj,sp,ja,jb,jc,x,y,z⟩
end Hept52

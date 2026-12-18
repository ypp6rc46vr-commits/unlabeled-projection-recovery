import Check119.F51CubeOblique
namespace F51Cube
open P50 Finset
noncomputable section
variable {n : ℕ} {X Y : Cloud n} {A B : Cloud 5} {v : Point} {a b c : Coord}

theorem Grid.no_slant (g : Grid X Y) (bad : ¬Same X Y) (hn : n ≤ 5)
    (ab : a≠b) (va : v a ≠ 0) (vb : v b ≠ 0)
    (eq : Same (shadow v a ∘ X) (shadow v a ∘ Y)) : False := by
  induction n with
  | zero => exact bad ⟨Equiv.refl _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases h : ∃ i j, X i=Y j
    · obtain ⟨i,j,e⟩ := h
      exact ih (g.cancel e) (fun q => bad ((P50.cancel i j e).mpr q)) (by omega)
        ((P50.cancel (X:=shadow v a ∘ X) (Y:=shadow v a ∘ Y) i j (congrArg _ e)).mp eq)
    push Not at h
    exact g.no_diagonal h (Nat.succ_pos _) hn ab va vb eq

theorem Grid.only_axes (g : Grid X Y) (bad : ¬Same X Y) (hn : n ≤ 5)
    {p : Equiv.Perm (Fin n)} (nz : v ≠ 0) (par : Parallel X Y p v) :
    ∃ a, ∀ k, k≠a → v k=0 := by
  obtain ⟨a,va⟩ : ∃ a,v a ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨a,fun k ka => ?_⟩
  by_contra vk
  exact g.no_slant bad hn ka.symm va vk (par.same a)

theorem Grid.axes_iff (g : Grid X Y) (bad : ¬Same X Y) (hn : n ≤ 5) (nz : v ≠ 0) :
    (∃ p, Parallel X Y p v) ↔ ∃ a, ∀ k, k≠a → v k=0 := by
  constructor
  · rintro ⟨p,e⟩
    exact g.only_axes bad hn nz e
  rintro ⟨a,h⟩
  obtain ⟨p,e⟩ := g a
  have va : v a ≠ 0 := by
    intro z
    exact nz (funext fun k => if w : k=a then w.symm ▸ z else h k w)
  refine ⟨p,fun i => ⟨(X i a - Y (p i) a)/v a,?_⟩⟩
  funext k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases ka : k=a
  · rw [ka,div_mul_cancel₀ _ va]
  rw [h _ ka,e _ _ ka,sub_self,mul_zero]

theorem Grid.unique_pair (g : Grid A B) (many : 3 ≤ (vals A c).card) :
    ∃ i j, A i=B j ∧ (∀ u, A u c=A i c → u=i) ∧ (∀ u, B u c=B j c → u=j) := by
  obtain ⟨i,uniq⟩ := single_fiber (fun u => A u c) many
  obtain ⟨a,b,ac,bc,ab⟩ := others c
  obtain ⟨s,h⟩ := g a
  obtain ⟨t,e⟩ := g b
  have right (u) (hu : B u c=B (s i) c) : u=s i := by
    obtain ⟨l,rfl⟩ := s.surjective u
    exact congrArg s (uniq l ((h l c ac.symm).trans (hu.trans (h i c ac.symm).symm)))
  have agree := right (t i) ((e i c bc.symm).symm.trans (h i c ac.symm))
  refine ⟨i,s i,?_,uniq,right⟩
  funext k
  by_cases ne : k=a
  · rw [ne,←agree];exact e i a ab
  exact h i k ne

theorem cube (g : Grid A B) (bad : ¬Same A B) (many : 3 ≤ (vals A c).card) :
    ∃ i j, A i=B j ∧ (∀ u, A u c=A i c → u=i) ∧ (∀ u, B u c=B j c → u=j) ∧
      ∀ (p : Equiv.Perm (Fin 5)) (w : Point), w ≠ 0 → Parallel A B p w →
        ∃ a, (∀ k, k≠a → w k=0) ∧ (a≠c → p i=j) := by
  obtain ⟨i,j,h,l,r⟩ := g.unique_pair many
  refine ⟨i,j,h,l,r,fun p w nw par => ?_⟩
  obtain ⟨a,wa⟩ := g.only_axes bad le_rfl nw par
  refine ⟨a,wa,fun ne => r _ ?_⟩
  obtain ⟨t,e⟩ := par i
  have q : A i c-B (p i) c=t*w c := congrFun e c
  rw [h,wa c ne.symm,mul_zero] at q
  exact (sub_eq_zero.mp q).symm

end
end F51Cube
#print axioms F51Cube.Grid.no_slant
#print axioms F51Cube.Grid.only_axes
#print axioms F51Cube.Grid.axes_iff
#print axioms F51Cube.Grid.unique_pair
#print axioms F51Cube.cube

import Check119.F51CubeEven
namespace F51Cube
open P50 Finset
noncomputable section
variable {X Y : Cloud 4}

abbrev Label := (Fin 4) ⊕ (Fin 4)
abbrev Corner (X : Cloud 4) := (k : Coord) → ↥(vals X k)

def Grid.corner (g : Grid X Y) : Label → Corner X :=
  Sum.elim (fun i k => ⟨X i k,mem_image_of_mem _ (mem_univ i)⟩)
    (fun j k => ⟨Y j k,g.in_vals k j⟩)

theorem Grid.flip (g : Grid X Y) (off : ∀ i j, X i≠Y j) (a : Label) (c : Coord) :
    ∃ b, a.isLeft ≠ Sum.isLeft b ∧ g.corner a c ≠ g.corner b c ∧
      ∀ k, k≠c → g.corner a k=g.corner b k := by
  obtain ⟨p,h,e⟩ := g.move off c
  rcases a with i|j
  · exact ⟨.inr (p i),by simp,fun z => h i (congrArg Subtype.val z),
      fun k ne => Subtype.ext (e i k ne)⟩
  obtain ⟨i,rfl⟩ := p.surjective j
  exact ⟨.inl i,by simp,fun z => h i (congrArg Subtype.val z.symm),
    fun k ne => Subtype.ext (e i k ne).symm⟩

theorem Grid.vertices (g : Grid X Y) (off : ∀ i j,X i≠Y j) :
    Function.Bijective g.corner := by
  rw [Fintype.bijective_iff_surjective_and_card]
  have size := g.two_vals off (by decide) (by decide)
  constructor
  · intro v
    have cover (S : Finset Coord) : ∃ a, ∀ k ∈ S, g.corner a k=v k := by
      induction S using Finset.induction_on with
      | empty => exact ⟨.inl 0,by simp⟩
      | @insert c S hc ih =>
        obtain ⟨a,s⟩ := ih
        by_cases matchc : g.corner a c=v c
        · refine ⟨a,fun k hk => ?_⟩
          rcases mem_insert.mp hk with rfl|h
          · exact matchc
          exact s k h
        obtain ⟨b,_,different,rest⟩ := g.flip off a c
        refine ⟨b,fun k hk => ?_⟩
        rcases mem_insert.mp hk with rfl|h
        · exact Subtype.ext (other (size k).le (g.corner a k).2 (g.corner b k).2 (v k).2
            (fun e => different (Subtype.ext e.symm)) (fun e => matchc (Subtype.ext e.symm)))
        exact (rest k (fun t => hc (t ▸ h))).symm.trans (s k h)
    obtain ⟨a,e⟩ := cover univ
    exact ⟨a,funext (fun k => e k (mem_univ _))⟩
  simp [Label,Corner,Fintype.card_pi,size,Coord]

theorem Grid.alternate (g : Grid X Y) (off : ∀ i j,X i≠Y j) (a b : Label)
    (c : Coord) (ne : g.corner a c ≠ g.corner b c)
    (rest : ∀ k, k≠c → g.corner a k=g.corner b k) : a.isLeft ≠ b.isLeft := by
  obtain ⟨r,t,d,e⟩ := g.flip off a c
  have same : r=b := by
    apply (g.vertices off).1
    funext k
    by_cases kc : k=c
    · subst k
      exact Subtype.ext (other (g.two_vals off (by decide) (by decide) c).le
        (g.corner a c).2 (g.corner r c).2 (g.corner b c).2
        (fun h => d (Subtype.ext h.symm)) (fun h => ne (Subtype.ext h.symm)))
    exact (e k kc).symm.trans (rest k kc)
  exact same ▸ t

end
end F51Cube
#print axioms F51Cube.Grid.flip
#print axioms F51Cube.Grid.vertices
#print axioms F51Cube.Grid.alternate

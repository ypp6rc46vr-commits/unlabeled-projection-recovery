import Check119.Cyclic122Chart
noncomputable section
namespace Cyclic122
open Polynomial Module Finset MeasureTheory
open scoped Classical
variable {m D k n : ℕ} {T : Finset Node} {G : Finset ℝ} {A : Family} {x : Fin n → ℝ}
theorem moved_sub (m : ℕ) (h : G ⊆ atFinite T) : moved m G ⊆ T.image (slide m) := by
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem (slide m) (finite_mem.mp (h hw))

theorem projective_rank (hd : 2 ≤ D) (size : 3*D+1 ≤ T.card)
    (f : Free A G) (sub : G ⊆ atFinite T) (bad : ¬Works D T) : G.card ≤ 2*D+2 := by
  obtain ⟨m,h⟩ := away T
  have n : (m:ℝ) ∉ G := fun k => h (finite_mem.mp (sub k))
  have w := dimension_upper hd (by rwa [card_image_of_injOn (slide_inj h)])
    (slide_free n f) (moved_sub m sub) (chart_match h bad)
  rwa [moved_card] at w

theorem completion (h : AlgebraicIndependent (base (atFinite T)) x) :
    (T ∪ Affine (nodes x)).card=T.card+n ∧
    (nodes x).card=n ∧ ∀ m : ℕ,some (m:ℝ) ∉ T ∪ Affine (nodes x) →
      Preset (hold (atFinite T)) ((T ∪ Affine (nodes x)).image (slide m)) (moved m (nodes x)) := by
  obtain ⟨p,g,t⟩ := preset_of_independent h
  rw [Fintype.card_fin] at t
  have d : Disjoint T (Affine (nodes x)) := by
    apply disjoint_left.mpr
    intro y hy k
    obtain ⟨z,hz,rfl⟩ := mem_image.mp k
    exact disjoint_left.mp g (finite_mem.mpr hy) hz
  have s : nodes x ⊆ atFinite (T ∪ Affine (nodes x)) := fun y hy =>
    finite_mem.mpr (mem_union.mpr (Or.inr (mem_image_of_mem _ hy)))
  refine ⟨by rw [card_union_of_disjoint d,Affine,card_image_of_injective _ (Option.some_injective ℝ),t],
    t,fun m u => ⟨moved_sub m s,slide_free (fun k => u (finite_mem.mp (s k))) p.2.1,?_⟩⟩
  intro y hy z b
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  cases w with
  | none => exact map_zero b.val
  | some v =>
    have n : v ∉ nodes x := fun k => z (mem_image_of_mem _ k)
    have l : some v ∈ T := (mem_union.mp hw).resolve_right (by simpa [Affine])
    have e : b.val v=0 := p.2.2 v (mem_union.mpr (Or.inl (finite_mem.mpr l))) n b
    simp [slide,Derivation.leibniz_inv,e,Derivation.map_natCast]

theorem success (hd : 2 ≤ D) (hk : 1 ≤ k) (ku : k ≤ D) (size : 3*D+k ≤ T.card+n)
    (few : T.card < cutoff D k) (h : AlgebraicIndependent (base (atFinite T)) x) :
    Works D (T ∪ Affine (nodes x)) := by
  obtain ⟨a,b,p⟩ := completion h
  obtain ⟨m,w⟩ := away (T ∪ Affine (nodes x))
  have c := card_image_of_injOn (slide_inj w)
  by_contra bad
  exact chart_match w bad (affine_success hd hk ku (by omega)
    (p m w) (by rw [moved_card,b,c,a,Nat.add_sub_cancel];exact few))

theorem almost_all (hd : 2 ≤ D) (hk : 1 ≤ k) (ku : k ≤ D) (size : 3*D+k ≤ T.card+n)
    (few : T.card < cutoff D k) : ∀ᵐ x : Fin n → ℝ ∂volume,Works D (T ∪ Affine (nodes x)) :=
  (ae_generic _ _).mono (fun _ => success hd hk ku size few)

theorem minimal (hd : 2 ≤ D) (size : 3*D+1 ≤ T.card+n)
    (few : T.card < barrier D) (h : AlgebraicIndependent (base (atFinite T)) x) :
    Works D (T ∪ Affine (nodes x)) := by
  apply success hd (k:=1) le_rfl (by omega) size _ h
  simpa only [cutoff,if_neg (show 1 ≠ D by omega),Nat.add_sub_cancel,lim,barrier] using few

theorem final_row {x : Fin 1 → ℝ} (hd : 2 ≤ D) (size : T.card=4*D-1)
    (h : AlgebraicIndependent (base (atFinite T)) (x : Fin 1 → ℝ)) :
    Works D (T ∪ Affine (nodes x)) :=
  success hd (k:=D) (by omega) le_rfl (by omega) (by simp [cutoff];omega) h
end Cyclic122
#print axioms Cyclic122.projective_rank
#print axioms Cyclic122.completion
#print axioms Cyclic122.success
#print axioms Cyclic122.almost_all
#print axioms Cyclic122.minimal
#print axioms Cyclic122.final_row

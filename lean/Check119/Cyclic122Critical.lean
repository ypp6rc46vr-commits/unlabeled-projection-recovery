import Check119.Cyclic122Main
noncomputable section
namespace Cyclic122
open Polynomial Module Finset
open scoped Classical
variable {m D k n : ℕ} {T : Finset Node} {G S W : Finset ℝ} {A : Family} {x : Fin n → ℝ}

theorem critical_lim (hd : 2 ≤ D) (hk : 1 ≤ k) (h : k < D)
    (p : Preset A W G) (size : W.card=3*D+k) (e : W.card-G.card=cutoff D k)
    (bad : ¬ Works D (Affine W)) : Covered (lim D k) (W \ G) := by
  apply critical_cover h (by rw [card_sdiff_of_subset p.1,e])
  rcases necessary hd hk size.ge p bad with w|w|⟨s,_⟩
  · rw [cutoff,if_neg h.ne,lim] at e;omega
  · exact w
  rw [cutoff,if_neg h.ne,lim] at e;omega

theorem force_cover (h : k < D) (c : S.card=cutoff D k)
    (p : Covered (lim D k) S) : Forced D k S := by
  have hi : lim D k < D := by unfold lim;omega
  obtain ⟨p,q,dp,dq,n,z⟩ := p
  have g : ∀ x ∈ Affine S,hit (lim D k) p q x := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact real_hit (z t ht)
  refine ⟨c,fun U a => ?_⟩
  rw [cutoff,if_neg h.ne] at a
  have t := unstoppable dp dq n _ g (show 1 ≤ D-lim D k by omega) U (by omega)
  rwa [Nat.add_sub_of_le hi.le] at t

theorem critical_iff {y : Fin n → ℝ} (hd : 2 ≤ D) (hk : 1 ≤ k) (h : k < D)
    (c : S.card=cutoff D k) (m : S.card+n=3*D+k) (g : AlgebraicIndependent (base S) y) :
    (¬ Works D (Affine S ∪ Affine (nodes y))) ↔ Covered (lim D k) S := by
  obtain ⟨p,d,l⟩ := preset_of_independent g
  rw [Fintype.card_fin] at l
  have size : (S ∪ nodes y).card=3*D+k := by rw [card_union_of_disjoint d,l,m]
  constructor
  · intro e
    have z := critical_lim hd hk h p size (by omega) (by simpa [Affine,image_union] using e)
    rwa [union_sdiff_cancel_right d] at z
  intro t
  exact (force_cover h c t).2 _ (by
    rw [Affine,card_image_of_injective _ (Option.some_injective ℝ),l];omega)

def CriticalBad (D k : ℕ) (T : Finset Node) :=
  T.card=cutoff D k ∧ ∃ n,T.card+n=3*D+k ∧ ∃ y : Fin n → ℝ,
    AlgebraicIndependent (base (atFinite T)) y ∧ ¬ Works D (T ∪ Affine (nodes y))

theorem critical_upper (hd : 2 ≤ D) (hk : 1 ≤ k) (h : k < D)
    (f : Free A G) (sub : G ⊆ atFinite T) (bad : CriticalBad D k T) :
    G.card ≤ 2*lim D k+1 := by
  obtain ⟨c,n,tot,y,g,b⟩ := bad
  obtain ⟨a,l,p⟩ := completion g
  obtain ⟨m,w⟩ := away (T ∪ Affine (nodes y))
  have s := card_image_of_injOn (slide_inj w)
  have z := critical_lim hd hk h (p m w) (by omega) (by rw [moved_card,l];omega) (chart_match w b)
  have e : T.image (slide m) = (T ∪ Affine (nodes y)).image (slide m) \ moved m (nodes y) := by
    have left := image_mono (f:=slide m) (show T ⊆ T ∪ Affine (nodes y) from subset_union_left)
    have d : Disjoint T (Affine (nodes y)) := by
      rw [←card_union_eq_card_add_card]
      simpa [Affine,card_image_of_injective _ (Option.some_injective ℝ),l] using a
    ext x
    rw [mem_sdiff]
    constructor
    · intro hx
      refine ⟨left hx,?_⟩
      intro k
      obtain ⟨t,r,rfl⟩ := mem_image.mp hx
      obtain ⟨u,v,e⟩ := mem_image.mp k
      have a : some u ∈ Affine (nodes y) := mem_image_of_mem _ v
      have j : some u=t := slide_inj w (mem_union.mpr (Or.inr a)) (mem_union.mpr (Or.inl r)) e
      exact disjoint_left.mp d r (j ▸ a)
    rintro ⟨q,r⟩
    obtain ⟨t,hx,rfl⟩ := mem_image.mp q
    rcases mem_union.mp hx with j|j
    · exact mem_image_of_mem _ j
    obtain ⟨u,v,rfl⟩ := mem_image.mp j
    exact (r (mem_image_of_mem _ v)).elim
  rw [←e] at z
  have v : (m:ℝ) ∉ G := fun q => w (mem_union.mpr (Or.inl (finite_mem.mp (sub q))))
  have t := covered_rank z (slide_free v f) (moved_sub m sub)
  rwa [moved_card] at t
end Cyclic122
#print axioms Cyclic122.critical_lim
#print axioms Cyclic122.force_cover
#print axioms Cyclic122.critical_iff
#print axioms Cyclic122.critical_upper

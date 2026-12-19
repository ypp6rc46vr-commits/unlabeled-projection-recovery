import Check119.Q122Forms
namespace Q122
open Cube122 Module Finset Algebra
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def take3 (f : Four V) : Forms V := fun i => f i.castSucc
omit [FiniteDimensional ℝ V] in
theorem cover4 (f : Four V) (e : ∑ i,f i=0) {P : Dual ℝ V → Prop}
    (sub : ∀ x y,P x → P y → P (x+y)) (neg : ∀ x,P x → P (-x))
    (a : ∀ i,P (take3 f i)) : ∀ i,P (f i) := by
  have s : f 3 = -(f 0+f 1+f 2) := eq_neg_of_add_eq_zero_right (by
    rw [Fin.sum_univ_four] at e;exact e)
  intro i;fin_cases i
  · exact a 0
  · exact a 1
  · exact a 2
  · change P (f 3);rw [s]
    exact neg _ (sub _ _ (sub _ _ (a 0) (a 1)) (a 2))

omit [FiniteDimensional ℝ V] in
theorem span3 (f : Four V) (e : ∑ i,f i=0) :
    Submodule.span ℝ (Set.range (take3 f)) = Submodule.span ℝ (Set.range f) := by
  refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨i.castSucc,rfl⟩)) ?_
  let W := Submodule.span ℝ (Set.range (take3 f))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact cover4 f e (P:=fun x => x ∈ W) (fun _ _ => W.add_mem) (fun _ => W.neg_mem)
    (fun j => Submodule.subset_span (Set.mem_range_self j)) i

def delta4 (f g : Four V) (s : Equiv.Perm S) : Four V := fun i => g (s i) - f i
def price (r k : ℕ) := k*(3-k)+r*(3-(r-k))

theorem pivots (f g : Four V) (c : ∑ i,f i=0) (e : ∑ i,g i=0)
    (sep : joint f g) (s : Equiv.Perm S) {r k : ℕ} (hr : finrank ℝ V = r)
    (hk : finrank ℝ (Submodule.span ℝ (Set.range (delta4 f g s))) = k) :
    r ≤ k+3 ∧ k ≤ 3 ∧ FieldCost f g r (price r k) := by
  let u := delta4 f g s
  have t : ∑ i,u i = 0 := by
    unfold u delta4;rw [sum_sub_distrib,Equiv.sum_comp s g,c,e,sub_self]
  have h (z : V) (nz : z ≠ 0) :
      (∃ i,take3 u i z ≠ 0) ∨ (∃ i,take3 f i z ≠ 0) := by
    by_contra! a
    have all (l : Four V) (e : ∑ i,l i=0) (b : ∀ i,take3 l i z=0) :=
      cover4 l e (P:=fun x => x z=0) (by intros;simp_all only [LinearMap.add_apply,add_zero])
        (by intros;simp_all only [LinearMap.neg_apply,neg_zero]) b
    apply nz
    apply sep z (all f c a.2)
    intro i
    obtain ⟨j,rfl⟩ := s.surjective i
    simpa [u,delta4,all f c a.2] using all u t a.1 j
  have rk : finrank ℝ (Submodule.span ℝ (Set.range (take3 u))) = k := by rw [span3 u t];exact hk
  obtain ⟨K,l,b,bu,bf⟩ := two_groups _ _ h hr rk
  have bound : r ≤ k+3 := by
    let A := Submodule.span ℝ (Set.range (take3 u))
    let W := A.dualCoannihilator
    have dim : k + finrank ℝ W = r := by
      rw [←hr,←rk]
      exact Subspace.finrank_add_finrank_dualCoannihilator_eq A
    let g : Forms W := fun i => (take3 f i).comp W.subtype
    have sp : full g := by
      intro x eq;by_contra ne
      rcases h x.val (fun e => ne (Subtype.ext e)) with ⟨i,hi⟩|⟨i,hi⟩
      · exact hi ((Submodule.mem_dualCoannihilator _).mp x.property _
          (Submodule.subset_span (Set.mem_range_self i)))
      exact hi (eq i)
    have w : finrank ℝ W ≤ 3 := by simpa using LinearMap.finrank_le_finrank_of_injective (full_inj _ sp)
    omega
  refine ⟨bound,?_,K,l,b,fun j i => ?_⟩
  · rw [←rk]
    simpa using finrank_range_le_card (take3 u) (R:=ℝ)
  · have all (f : Four V) (e : ∑ i,f i=0) (p : ∀ i,take3 f i (b j) ∈ K) :=
      cover4 f e (P:=fun x => x (b j) ∈ K)
        (fun _ _ => K.add_mem) (fun _ => K.neg_mem) p
    refine ⟨all f c (bf j) i,?_⟩
    obtain ⟨m,rfl⟩ := s.surjective i
    simpa [u,delta4] using K.add_mem (all u t (bu j) m) (all f c (bf j) m)
end
end Q122
#print axioms Q122.pivots

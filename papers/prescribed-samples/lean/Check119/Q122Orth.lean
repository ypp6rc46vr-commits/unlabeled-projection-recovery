import Check119.Q122Signs
namespace Q122
open Module Finset Algebra
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem full_inj (f : Forms V) (h : full f) : Function.Injective (LinearMap.pi f) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x e => h x (fun i => congrFun e i)))

theorem orth (f g : Forms V) (hs : full f) (r : finrank ℝ V = 3)
    (q : ∀ z, (∑ i,(f i z)^2) = ∑ i,(g i z)^2) :
    ∃ K : IntermediateField ℚ ℝ, trdeg ℚ K ≤ 3 ∧
      ∃ b : Basis (Fin 3) ℝ V, ∀ j i, f i (b j) ∈ K ∧ g i (b j) ∈ K := by
  obtain ⟨u,w,hu,t⟩ := orient f g hs
  have e (z) : ∑ i,u i z*w i z = 0 := by
    have h : ∑ i,u i z*w i z = ∑ i, ((f i z)^2-(g i z)^2) := by
      apply sum_congr rfl
      intro i _
      rcases t i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp <;> ring
    rw [h,sum_sub_distrib,q,sub_self]
  let a : V ≃ₗ[ℝ] Fin 3 → ℝ := LinearEquiv.ofBijective (LinearMap.pi u)
    ⟨full_inj u hu,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [r,Module.finrank_pi,Fintype.card_fin])).mp (full_inj u hu)⟩
  let b := Basis.ofEquivFun a
  have read (i j) : u i (b j) = if i=j then 1 else 0 := by
    change a (b j) i = _
    simp [b,Basis.coe_ofEquivFun,Pi.single_apply]
  have skew (i j) : w i (b j) + w j (b i) = 0 := by
    have m : ∑ k, (u k (b i)*w k (b j) + u k (b j)*w k (b i)) = 0 := by
      have y : ∑ k, (u k (b i)*w k (b j) + u k (b j)*w k (b i)) =
          (∑ k,u k (b i+b j)*w k (b i+b j)) - (∑ k,u k (b i)*w k (b i)) -
          ∑ k,u k (b j)*w k (b j) := by
        rw [←sum_sub_distrib,←sum_sub_distrib]
        apply sum_congr rfl
        intro k _;simp only [map_add];ring
      rw [y,e,e,e];ring
    simpa [read,ite_mul,sum_add_distrib] using m
  let x : Fin 3 → ℝ := ![w 0 (b 1),w 0 (b 2),w 1 (b 2)]
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have mk (i) : x i ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have dec (i j) (h : w i (b j) ∈ K) : w j (b i) ∈ K := by
    rw [show w j (b i) = -w i (b j) by linarith [skew i j]]
    exact K.neg_mem h
  have wm (i j) : w i (b j) ∈ K := by
    by_cases a : i=j
    · subst i;rw [show w j (b j) = 0 by linarith [skew j j]];exact K.zero_mem
    fin_cases i <;> fin_cases j <;> first | contradiction | exact mk 0 | exact mk 1 | exact mk 2 | exact dec 0 1 (mk 0) | exact dec 0 2 (mk 1) | exact dec 1 2 (mk 2)
  refine ⟨K,by simpa using trdeg_adjoin ℚ x,b,fun j i => ?_⟩
  have um : u i (b j) ∈ K := by rw [read];split <;> simp
  have two : (2:ℝ) ∈ K := by norm_num
  constructor
  · rw [show f i (b j) = (u i (b j)+w i (b j))/2 by
      rcases t i with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> simp]
    exact K.div_mem (K.add_mem um (wm _ _)) two
  · rcases t i with ⟨a,c⟩|⟨a,c⟩
    · rw [show g i (b j) = (u i (b j)-w i (b j))/2 by rw [a,c];simp]
      exact K.div_mem (K.sub_mem um (wm _ _)) two
    · rw [show g i (b j) = (w i (b j)-u i (b j))/2 by rw [a,c];simp]
      exact K.div_mem (K.sub_mem (wm _ _) um) two
end
end Q122
#print axioms Q122.orth

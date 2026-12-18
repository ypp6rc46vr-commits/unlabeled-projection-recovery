import Check119.F51PlaneMatrix
namespace F51Plane
open P50 MvPolynomial Finset Tri119
noncomputable section

def probe (i j : H) (k : T) : ℝ :=
  if k.1=i ∨ k.1=j then if k.2=0 then 1 else 0 else if k.2=1 then 1 else 0

theorem specialize {σ : Matching} (f : Free σ) {i j : H} (ne : i≠j) (e : Even σ i j)
    (z : Col → ℝ) (k : ((mat σ).map (aeval (probe i j))).mulVec z = 0) : z = 0 := by
  obtain ⟨eq,pin⟩ := (apply_mat _ _ _).mp k
  let x := fun (l : Fin 2) (a : H) => z (false,a,l)
  let y := fun (l : Fin 2) (a : H) => z (true,a,l)
  have a (u) (hu : u=i ∨ u=j) (p : H) : x 0 p = y 0 (σ u p) :=
    sub_eq_zero.mp (by simpa [test,probe,hu,x,y] using eq u p)
  have b (u) (l : u≠i) (r : u≠j) (p : H) : x 1 p = y 1 (σ u p) :=
    sub_eq_zero.mp (by simpa [test,probe,l,r,x,y] using eq u p)
  have one := first f ne e (x 0) (y 0) (a i (Or.inl rfl)) (a j (Or.inr rfl)) (pin 0)
  have two := second f ne (x 1) (y 1) b (pin 1)
  funext c
  obtain ⟨s,r,d⟩ := c
  cases s <;> fin_cases d
  · exact (one r).1
  · exact (two r).1
  · exact (one r).2
  · exact (two r).2

theorem collapse (v : T → ℝ) (alg : AlgebraicIndependent ℚ v) {σ : Matching} (f : Free σ)
    (X Y : Side 4 2) (eq : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i) :
    X 0 = Y 0 := by
  obtain ⟨i,j,ne,e⟩ := even_pair σ
  let z : Col → ℝ := fun c =>
    (if c.1 then Y c.2.1 c.2.2 else X c.2.1 c.2.2) - X 0 c.2.2
  have kernel : ((mat σ).map (aeval v)).mulVec z = 0 := by
    rw [apply_mat]
    refine ⟨fun u a => ?_,fun k => sub_self _⟩
    have q := eq u a
    simp only [proj,Fin.sum_univ_two,smul_eq_mul] at q
    simp [test,z]
    linear_combination q
  have vanish := transport _ _ _ alg (specialize f ne e) z kernel
  funext k
  exact (sub_eq_zero.mp (show Y 0 k - X 0 k = 0 from congrFun vanish (true,0,k))).symm

theorem upper (v : T → ℝ) (alg : AlgebraicIndependent ℚ v) : works v := by
  intro X Y h
  by_contra bad
  have off (a b) : X a ≠ Y b := by
    intro e
    apply bad
    apply (cancel a b e).mpr
    let f : Fin 4 × Fin 2 → T := fun k => (k.1.castSucc,k.2)
    have fi : Function.Injective f := by
      rintro ⟨i,j⟩ ⟨l,r⟩ t
      simp [f] at t
      exact Prod.ext t.1 t.2
    apply Q122.four (d:=2) (by decide) (v ∘ f) (alg.comp f fi)
    intro i
    exact (cancel (X:=fun a => proj v (X a) i.castSucc)
      (Y:=fun b => proj v (Y b) i.castSucc) a b (by simp [e])).mp (h i.castSucc)
  unfold Same at h
  choose σ eq using h
  have free : Free σ := by
    intro a i j same
    have c := Q122Count.capacity (by decide : 2 ≤ 2) (Q122Count.spark_of_independent v alg)
      _ _ (off a (σ i a))
    obtain ⟨p,hp⟩ := card_eq_one.mp (le_antisymm c (card_pos.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,eq i a⟩⟩))
    have b : j ∈ ({p} : Finset H) := by
      rw [←hp]
      exact mem_filter.mpr ⟨mem_univ _,(eq j a).trans (by rw [show σ j a=σ i a from same.symm])⟩
    have g : i ∈ ({p} : Finset H) := by rw [←hp];exact mem_filter.mpr ⟨mem_univ _,eq i a⟩
    exact (mem_singleton.mp g).trans (mem_singleton.mp b).symm
  exact off 0 0 (collapse v alg free X Y eq)

end
end F51Plane
#print axioms F51Plane.specialize
#print axioms F51Plane.collapse
#print axioms F51Plane.upper

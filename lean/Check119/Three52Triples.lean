import Check119.Pow50
namespace Three52
open P50
variable {I : Type} {d n : ℕ} {A : I → Vec d →ₗ[ℝ] ℝ} {J : Finset I}

def Amb (A : I → Vec d →ₗ[ℝ] ℝ) (J : Finset I) (n : ℕ) :=
  ∃ X Y : Fin n → Vec d, ¬Same X Y ∧ ∀ i ∈ J,Same (A i ∘ X) (A i ∘ Y)

theorem pair (x y : Vec d) (nx : x ≠ 0) (ny : y ≠ 0)
    (h : ∀ i ∈ J,A i x = 0 ∨ A i y = 0) : Amb A J 3 := by
  let X := ![x,y,(0 : Vec d)]
  let Y := ![(0 : Vec d),x+y,0]
  refine ⟨X,Y,?_,?_⟩
  · rintro ⟨p,hp⟩
    have w := hp 0
    generalize p 0 = j at w
    fin_cases j <;> simp [X,Y,nx,ny] at w
  intro i hi
  rcases h i hi with e|e
  · refine ⟨Equiv.refl _,?_⟩
    intro j;fin_cases j <;> simp [X,Y,e]
  refine ⟨Equiv.swap 0 1,?_⟩
  intro j;fin_cases j <;> simp [X,Y,e,Equiv.swap_apply_def]

theorem triangle (x y : Vec d) (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (h : ∀ i ∈ J,A i x = 0 ∨ A i y = 0 ∨ A i x=A i y) : Amb A J 3 := by
  let X := ![x,-y,y-x]
  let Y := ![-x,y,x-y]
  refine ⟨X,Y,?_,?_⟩
  · rintro ⟨p,hp⟩
    have w := hp 0
    generalize p 0 = j at w
    fin_cases j
    · apply nx
      funext j
      have z : x j = -x j := congrFun w j
      change x j = 0
      linarith
    · exact ne w
    · exact ny (by simpa [X,Y] using w.symm)
  intro i hi
  rcases h i hi with e|e|e
  · refine ⟨Equiv.swap 1 2,?_⟩
    intro j;fin_cases j <;> simp [X,Y,e,Equiv.swap_apply_def]
  · refine ⟨Equiv.swap 0 2,?_⟩
    intro j;fin_cases j <;> simp [X,Y,e,Equiv.swap_apply_def]
  refine ⟨Equiv.swap 0 1,?_⟩
  intro j;fin_cases j <;> simp [X,Y,e,Equiv.swap_apply_def]

theorem block (A : I → Vec d →ₗ[ℝ] ℝ) (B : Finset I) (h : B.card < d) :
    ∃ u : Vec d,u ≠ 0 ∧ ∀ i ∈ B,A i u = 0 :=
  Double122.singular A B (by simpa [Vec])

theorem triple_blocks (A : I → Vec d →ₗ[ℝ] ℝ) (hd : 2 ≤ d) (B C : Finset I)
    (b : B.card < d) (c : C.card < d) (l : I)
    (cover : ∀ i ∈ J,i ∈ B ∨ i ∈ C ∨ i=l) : Amb A J 3 := by
  classical
  obtain ⟨u,nu,hu⟩ := block A B b
  obtain ⟨v,nv,hv⟩ := block A C c
  by_cases z : A l u = 0
  · exact pair u v nu nv (fun i hi => by
      rcases cover i hi with w|w|rfl
      · exact Or.inl (hu i w)
      · exact Or.inr (hv i w)
      · exact Or.inl z)
  by_cases w : A l v = 0
  · exact pair u v nu nv (fun i hi => by
      rcases cover i hi with e|e|rfl
      · exact Or.inl (hu i e)
      · exact Or.inr (hv i e)
      · exact Or.inr w)
  let x := A l v • u
  let y := A l u • v
  have nx : x ≠ 0 := smul_ne_zero w nu
  have ny : y ≠ 0 := smul_ne_zero z nv
  have a (i) (hi : i ∈ B) : A i x=0 := by unfold x;rw [map_smul,hu i hi,smul_zero]
  have g (i) (hi : i ∈ C) : A i y=0 := by unfold y;rw [map_smul,hv i hi,smul_zero]
  by_cases eq : x=y
  · obtain ⟨r,nr,hr⟩ := block A {l} (by simp;omega)
    apply pair x r nx nr
    intro i hi
    rcases cover i hi with e|e|rfl
    · exact Or.inl (a i e)
    · exact Or.inl (eq.symm ▸ g i e)
    · exact Or.inr (hr _ (Finset.mem_singleton_self _))
  apply triangle x y nx ny eq
  intro i hi
  rcases cover i hi with e|e|rfl
  · exact Or.inl (a i e)
  · exact Or.inr (Or.inl (g i e))
  exact Or.inr (Or.inr (by simp [x,y,mul_comm]))
end Three52
#print axioms Three52.pair
#print axioms Three52.triangle
#print axioms Three52.triple_blocks

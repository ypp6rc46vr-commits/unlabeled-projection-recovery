import Check119.Lower53Ratios
set_option maxHeartbeats 1600000
namespace Rainbow53
open P50 Finset
variable {d D : ℕ}

def cloud (a b : C → Vec d) : Fin 7 → Vec d :=
  ![a 0,a 1,a 2,a 0+a 1+a 2,b 1+b 2,b 0+b 2,b 0+b 1]

def invol (j : C) : Fin 7 → Fin 7 :=
  ![(![0,6,5,4,3,2,1] : Fin 7 → Fin 7),
    ![6,1,4,5,2,3,0],![5,4,2,6,1,0,3]] j

def star (j : C) : Equiv.Perm (Fin 7) :=
  ⟨invol j,invol j,by intro x;fin_cases j <;> fin_cases x <;> rfl,by intro x;fin_cases j <;> fin_cases x <;> rfl⟩

def cycle : Equiv.Perm (Fin 7) :=
  ⟨![1,2,0,3,6,4,5],![2,0,1,3,5,6,4],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem at_star (f : Vec d →ₗ[ℝ] ℝ) (a b : C → Vec d) (j : C) (za : f (a j)=0) (zb : f (b j)=0) :
    Same (f ∘ cloud a b) (f ∘ cloud b a) := by
  refine ⟨star j,fun i => ?_⟩
  fin_cases j <;> fin_cases i <;> simp [star,invol,cloud] at * <;> linarith

theorem at_cycle (f : Vec d →ₗ[ℝ] ℝ) (a b : C → Vec d)
    (h : ∀ i,f (a i)=f (b (i+1))) :
    Same (f ∘ cloud a b) (f ∘ cloud b a) := by
  have x : f (a 0)=f (b 1) := h 0
  have y : f (a 1)=f (b 2) := h 1
  have z : f (a 2)=f (b 0) := h 2
  refine ⟨cycle,fun i => ?_⟩
  fin_cases i <;> simp [cloud,cycle,x,y,z] <;> ring

theorem from_test (a b : C → Vec d) (F : Vec d → ℝ)
    (gap : F 0 -F (a 0) -F (a 1) -F (a 2) + F (a 0+a 1) + F (a 0+a 2) + F (a 1+a 2) - F (a 0+a 1+a 2) ≠
      F 0 -F (b 0) -F (b 1) -F (b 2) + F (b 0+b 1) + F (b 0+b 2) + F (b 1+b 2) - F (b 0+b 1+b 2)) :
    ¬Same (cloud a b) (cloud b a) := by
  rintro ⟨p,hp⟩
  have e : ∑ i,F (cloud a b i) = ∑ i,F (cloud b a i) :=
    Fintype.sum_equiv p _ _ (fun i => congrArg F (hp i))
  simp [cloud,Fin.sum_univ_succ] at e
  exact gap (by linarith)
end Rainbow53

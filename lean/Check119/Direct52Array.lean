import Check119.Direct52Grid
set_option maxHeartbeats 1200000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}
variable {I : Type} {n : ℕ} {v : I × Fin d → ℝ} {X Y : Fin n → Vec d}
  {g : Fin q → Equiv.Perm (Fin n)}
variable {α : Type} [Fintype α] [DecidableEq α] {x y : Fin n → Fin q → α} {e : α → Vec d}

open DirectBox52

def freq (x : Fin n → Fin q → α) (z : Fin q → α) := (univ.filter fun i => x i=z).card
def weight (x y : Fin n → Fin q → α) (z : Fin q → α) : ℤ := (freq x z:ℤ) - freq y z

omit [Fintype α] in
theorem hit (x : Fin n → Fin q → α) (i) : 0<freq x (x i) :=
  card_pos.mpr ⟨i,by simp⟩

omit [Fintype α] in
theorem missing (x : Fin n → Fin q → α) (z) (h : ∀ i,x i≠z) : freq x z=0 := by
  simp [freq,h]

theorem total (x : Fin n → Fin q → α) : ∑ z,freq x z=n := by
  unfold freq
  rw [←card_eq_sum_card_fiberwise (s:=univ) (f:=x) (t:=univ) (fun i _ => mem_univ _),card_univ,Fintype.card_fin]

theorem total_test (x : Fin n → Fin q → α) (f : (Fin q → α) → ℝ) :
    ∑ z,(freq x z:ℝ)*f z=∑ i,f (x i) := by
  have e (z) : (freq x z:ℝ)=∑ i,if x i=z then 1 else 0 := by simp [freq]
  simp only [e,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem one_line (z t : Fin q → α) (j) :
    (∑ u : α, if t=Function.update z j u then (1:ℤ) else 0) =
      if ∀ k,k≠j → t k=z k then 1 else 0 := by
  by_cases h : ∀ k,k≠j → t k=z k
  · have eq (u) : t=Function.update z j u ↔ t j=u := by
      constructor
      · intro a;rw [a,Function.update_self]
      intro e
      funext k
      by_cases w : k=j
      · rw [w,Function.update_self,e]
      rw [Function.update_of_ne w,h k w]
    simp [eq]; exact h
  have n (u) : t≠Function.update z j u := fun e => h (fun k l => by rw [e,Function.update_of_ne l])
  simp [n,h]

theorem Grid.zero (w : Grid X Y g α e x y) (j) (z : Fin q → α) :
    ∑ u,weight x y (Function.update z j u)=0 := by
  have form (a : Fin n → Fin q → α) (t) : (freq a t:ℤ)=∑ i,if a i=t then 1 else 0 := by simp [freq]
  simp only [weight,form,sum_sub_distrib]
  rw [sub_eq_zero,sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun u i => if y i=Function.update z j u then (1:ℤ) else 0)]
  apply Fintype.sum_equiv (g j)
  intro i
  rw [one_line,one_line]
  have u : (∀ k,k≠j → x i k=z k) ↔ (∀ k,k≠j → y (g j i) k=z k) :=
    forall_congr' fun k => forall_congr' fun ne => by rw [w.frozen j i k ne]
  simp only [u]

omit [Fintype α] [DecidableEq α] in
theorem Grid.separate (w : Grid X Y g α e x y) (c : Config v X Y g) (i k) : x i≠y k := by
  intro t
  exact c.off i k (sub_eq_zero.mp (by rw [w.rep,t,sub_self]))

omit [Fintype α] in
theorem Grid.norm (w : Grid X Y g α e x y) (c : Config v X Y g) (z) :
    (weight x y z).natAbs=freq x z + freq y z := by
  by_cases h : ∃ i,x i=z
  · obtain ⟨i,rfl⟩ := h
    have := missing y (x i) (fun k => (w.separate c i k).symm)
    simp [weight,this]
  push Not at h
  simp [weight,missing x z h]

theorem Grid.mass_eq (w : Grid X Y g α e x y) (c : Config v X Y g) :
    mass (weight x y)=2*n := by
  simp only [mass,w.norm c,sum_add_distrib,total,two_mul]

theorem Grid.labels (w : Grid X Y g α e x y) (c : Config v X Y g) (j) (i) :
    x i j ∈ vals (weight x y) j ∧ y i j ∈ vals (weight x y) j := by
  constructor
  · apply val_of
    intro n
    have := w.norm c (x i);have := hit x i;omega
  apply val_of
  intro n
  have := w.norm c (y i);have := hit y i;omega
end Direct52

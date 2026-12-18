import Check119.Mid53Triple
import Check119.Q122Prices
set_option maxHeartbeats 1600000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem Case.fourSteps (c : Case v X Y σ) (r : dim X Y=6)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) (ex : ∃ i,rank X Y (σ i)=2) :
    ∃ g h : Perm 6,rank X Y g=2 ∧ rank X Y h=2 ∧ count (L g ⊓ L h)=3 := by
  have hd := c.hd
  have m := c.m
  let S := univ.filter fun i => rank X Y (σ i)=2
  have k (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have l : 3*Fintype.card I ≤ (∑ i,rank X Y (σ i))+S.card := Q122.cost_lb _ 2 pos
  obtain ⟨i,hi⟩ := ex
  have ne : S.Nonempty := ⟨i,by simp [S,hi]⟩
  have w := c.cap (σ i)
  rw [r,hi,show price 6 6 6 2=20 by decide] at w
  obtain ⟨a,ha,b,hb,e⟩ := Hept52.far c.edge S 4 (by omega) ne
  have pair (x) (hx : x ∈ S) (y) (hy : y ∈ S) (t : count (L (σ x) ⊓ L (σ y)) ≤ 4) :
      3 ≤ count (L (σ x) ⊓ L (σ y)) ∧ (∑ i,rank X Y (σ i)) < d*6+10 := by
    have u : count (dual X Y (σ x))=5 := by have := count_dual X Y (σ x);have := k x hx;omega
    have v : count (dual X Y (σ y))=5 := by have := count_dual X Y (σ y);have := k y hy;omega
    obtain ⟨_,j,_,_,z,cap⟩ := two_bound c (σ x) (σ y)
    rw [r,u,v] at cap
    have lb : 3 ≤ count (dual X Y (σ x) ⊓ dual X Y (σ y)) := by omega
    have ub := j.trans t
    interval_cases count (dual X Y (σ x) ⊓ dual X Y (σ y)) <;> unfold fee cost at cap <;> constructor <;> omega
  have first := (pair a ha b hb e).2
  obtain ⟨x,hx,y,hy,f⟩ : ∃ x ∈ S,∃ y ∈ S,count (L (σ x) ⊓ L (σ y))<4 := by
    by_contra! all
    have := Pack53.packing c.edge S all
    omega
  have z := (pair x hx y hy f.le).1
  exact ⟨σ x,σ y,k x hx,k y hy,by omega⟩

theorem Case.fieldEight (c : Case v X Y σ) (r : dim X Y=6)
    (ag : rank X Y g=2) (ah : rank X Y h=2) (e : count (L g ⊓ L h)=3) :
    ∃ E : FieldQ, Gen E (K X Y) ∧ trdeg ℚ E ≤ ((8:ℕ):Cardinal) := by
  have x : count (dual X Y g)=5 := by have := count_dual X Y g;omega
  have y : count (dual X Y h)=5 := by have := count_dual X Y h;omega
  obtain ⟨_,u,_,_,w,_⟩ := two_bound c g h
  have t : count (dual X Y g ⊓ dual X Y h)=3 := by omega
  have ab : base ≤ dual X Y g ⊓ dual X Y h := le_inf (le_inf (base_K c.cx c.cy) (base_L _))
    (le_inf (base_K c.cx c.cy) (base_L _))
  have z := two (dual X Y g) (dual X Y h) _ (K X Y) ab inf_le_left inf_le_left
    inf_le_right g h inf_le_right inf_le_right rfl 6 (by rw [midSize c.cx r])
  rw [x,y,e,t] at z
  exact z

theorem frameEleven (k : count (K X Y)=7) (ag : rank X Y g=2) (ah : rank X Y h=2)
    (e : count (L g ⊓ L h)=3) :
    count (L g ⊔ L h)=11 ∧ L g ⊔ L h=G X Y g ⊔ G X Y h := by
  have z := midSum (L g) (L h)
  have a : count (L g)=7 := dimL g
  have b : count (L h)=7 := dimL h
  have y := midSum (G X Y g) (G X Y h)
  have u := mono (le_inf (kg X Y g) (kg X Y h))
  have := gdim k ag
  have := gdim k ah
  exact ⟨by omega,eq_of_le_of_finrank_le (sup_le_sup (lg X Y g) (lg X Y h))
    (show count (G X Y g ⊔ G X Y h) ≤ count (L g ⊔ L h) by omega)⟩
end
end Seven53

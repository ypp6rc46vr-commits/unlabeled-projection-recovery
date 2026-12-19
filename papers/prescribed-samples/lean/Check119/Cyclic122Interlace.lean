import Check119.Cyclic122Sharp
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
variable {l : ℕ} {x : Fin (2*l+1) → ℝ}

def left (i : Fin l) : Fin (2*l+1) := ⟨2*i.val,by omega⟩
def right (i : Fin l) : Fin (2*l+1) := ⟨2*i.val+1,by omega⟩
def lo (i : Fin (2*l-1)) : Fin (2*l+1) := ⟨i.val,by omega⟩
def hi (i : Fin (2*l-1)) : Fin (2*l+1) := ⟨i.val+1,by omega⟩

theorem alternate (m : StrictMono x) (hl : 1 ≤ l) :
    ∃ p q : Pol,p.natDegree ≤ l ∧ q.natDegree ≤ l ∧ four p q ≠ 0 ∧
      (∀ i,eval (x i) (four p q)=0) ∧
      ∀ i : Fin (2*l-1),∃ y,x (lo i)<y ∧ y<x (hi i) ∧ eval y (four p q)=0 := by
  let A := univ.image (x ∘ left)
  let B := univ.image (x ∘ right)
  have a : A.card=l := by
    unfold A
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    exact m.injective.comp (fun i j h => Fin.ext (by
      have := congrArg Fin.val h;dsimp [left] at this;omega))
  have b : B.card=l := by
    unfold B
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    exact m.injective.comp (fun i j h => Fin.ext (by
      have := congrArg Fin.val h;dsimp [right] at this;omega))
  have pa (i) : eval (x i) (nodeprod A)=0 ↔ i.val<2*l ∧ i.val%2=0 := by
    rw [nodeprod_eval]
    constructor
    · intro t
      obtain ⟨j,_,e⟩ := mem_image.mp t
      rw [←show left j=i from m.injective e]
      simp only [left];omega
    intro t
    exact mem_image.mpr ⟨⟨i.val/2,by omega⟩,mem_univ _,congrArg x (show left ⟨i.val/2,by omega⟩ = i from
      Fin.ext (by simp only [left];omega))⟩
  have pb (i) : eval (x i) (nodeprod B)=0 ↔ i.val<2*l ∧ i.val%2=1 := by
    rw [nodeprod_eval]
    constructor
    · intro t
      obtain ⟨j,_,e⟩ := mem_image.mp t
      rw [←show right j=i from m.injective e]
      simp only [right];omega
    intro t
    exact mem_image.mpr ⟨⟨i.val/2,by omega⟩,mem_univ _,congrArg x (show right ⟨i.val/2,by omega⟩ = i from
      Fin.ext (by simp only [right];omega))⟩
  let z := x (Fin.last (2*l))
  have na : eval z (nodeprod A) ≠ 0 := fun e => (lt_irrefl _) ((pa _).mp e).1
  have nb : eval z (nodeprod B) ≠ 0 := fun e => (lt_irrefl _) ((pb _).mp e).1
  let p := nodeprod A
  let c := eval z p / eval z (nodeprod B)
  let q := nodeprod B * C c
  have nc : c ≠ 0 := div_ne_zero na nb
  have qt : eval z q=eval z p := by simp [q,c,mul_div_cancel₀ _ nb]
  have qb (i) : eval (x i) q=0 ↔ i.val<2*l ∧ i.val%2=1 := by simp [q,nc,pb]
  have ne : eval (x 0) q ≠ 0 := by simp [qb]
  have p0 : eval (x 0) p=0 := (pa _).mpr (by simp;omega)
  have np : p ≠ 0 := fun e => na (by change eval z p=0;rw [e,eval_zero])
  have nq : q ≠ 0 := fun e => ne (by rw [e,eval_zero])
  have dn : p-q ≠ 0 := fun e => ne (by rw [←sub_eq_zero.mp e,p0])
  have sn : p+q ≠ 0 := fun e => ne (by
    have t := congrArg (eval (x 0)) e
    rwa [eval_add,p0,zero_add,eval_zero] at t)
  refine ⟨p,q,(nodeprod_deg _).trans_le a.le,
    (natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr nc) _).trans_le ((nodeprod_deg _).trans_le b.le),
    mul_ne_zero (mul_ne_zero (mul_ne_zero np nq) dn) sn,?_,?_⟩
  · intro i
    by_cases e : i.val<2*l
    · apply four_zero.mpr
      by_cases w : i.val%2=0
      · exact Or.inl ((pa _).mpr ⟨e,w⟩)
      exact Or.inr (Or.inl ((qb _).mpr ⟨e,by omega⟩))
    rw [show i=Fin.last _ from Fin.ext (by simp;omega)]
    apply four_zero.mpr
    exact Or.inr (Or.inr (Or.inl (by rw [eval_sub,qt,sub_self])))
  intro i
  let f := p^2-q^2
  have n (j) (u : j.val<2*l) (e : j.val%2=0) : eval (x j) f<0 := by
    have h : eval (x j) p=0 := (pa j).mpr ⟨u,e⟩
    have k : eval (x j) q ≠ 0 := by rw [Ne,qb];omega
    simp [f,h,sq_pos_of_ne_zero k]
  have t (j) (u : j.val<2*l) (e : j.val%2=1) : 0<eval (x j) f := by
    have h : eval (x j) q=0 := (qb j).mpr ⟨u,e⟩
    have k : eval (x j) p ≠ 0 := fun w => by have := (pa j).mp w;omega
    simp [f,h,sq_pos_of_ne_zero k]
  have e := m (show lo i<hi i by simp [lo,hi])
  have w : 0 ∈ (fun y => eval y f) '' Set.Ioo (x (lo i)) (x (hi i)) := by
    by_cases k : i.val%2=0
    · exact intermediate_value_Ioo e.le f.continuous.continuousOn
        ⟨n _ (by simp [lo];omega) k,t _ (by simp [hi];omega) (by simp [hi];omega)⟩
    exact intermediate_value_Ioo' e.le f.continuous.continuousOn
      ⟨n _ (by simp [hi];omega) (by simp [hi];omega),t _ (by simp [lo];omega) (by simp [lo];omega)⟩
  obtain ⟨y,r,h⟩ := w
  refine ⟨y,r.1,r.2,?_⟩
  change eval y (p^2-q^2)=0 at h
  rw [sq_sub_sq,mul_comm,eval_mul] at h
  have k : eval y ((p-q)*(p+q))=0 := eval_mul.trans h
  rw [four,mul_assoc (p*q),eval_mul,k,mul_zero]
end Cyclic122
#print axioms Cyclic122.alternate

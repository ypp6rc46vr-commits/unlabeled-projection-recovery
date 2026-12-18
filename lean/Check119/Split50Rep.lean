import Check119.Split50Axis
import Check119.Shift50Rep
namespace Flag50.Bad
open Tri119 P50 Finset
open scoped Classical
variable {s d : ℕ} {I : Type} {v : I × Fin d → ℝ} (a : Bad v s)

def left : J s → Prop := Sum.elim (fun _ => True) (fun _ => False)
theorem swap (i) (j : J s) : left (a.flip i j) ↔ ¬left j := by cases j <;> simp [flip,left]
theorem same (i) (j : J s) : proj v (a.points (a.flip i j)) i = proj v (a.points j) i := by
  cases j with
  | inl x => exact (a.agree i x).symm
  | inr y =>
    obtain ⟨x,rfl⟩ := (a.σ i).surjective y
    simpa [flip,points] using a.agree i x

theorem halves (P R : J s → Prop) (q : Equiv.Perm (J s))
    (qr : ∀ j,R (q j) ↔ ¬R j) :
    Fintype.card {j // R j ∧ P j} + Fintype.card {j // R j ∧ ¬P j} = s+1 := by
  let e : {j // R j} ≃ {j // ¬ R j} := q.subtypeEquiv fun j => by simp [qr j]
  have m := Fintype.card_congr e
  rw [Fintype.card_subtype_compl,Flag50.card] at m
  have u : Fintype.card {j // R j} = s+1 := by omega
  rw [Fintype.card_subtype] at u
  refine Eq.trans ?_ u
  rw [Fintype.card_subtype,Fintype.card_subtype]
  rw [← card_union_of_disjoint (disjoint_left.mpr (fun j x y => (mem_filter.mp y).2.2 (mem_filter.mp x).2.2))]
  congr 1
  ext j; simp;tauto

theorem representative (q : I) (u : Vec d) (nz : u≠0)
    (move : ∀ j,a.points (a.flip q j) - a.points j = u ∨ a.points (a.flip q j) - a.points j = -u) :
    ∃ R : J s → Prop, (∀ j,R (a.flip q j) ↔ ¬R j) ∧
      ∀ i,proj v u i ≠ 0 → ∃ e : {j // R j ∧ left j} ≃ {j // R j ∧ ¬left j},
        ∀ j,proj v (a.points j.val) i = proj v (a.points (e j).val) i := by
  let R (j : J s) := a.points (a.flip q j) - a.points j = u
  have nu : -u≠u := by
    intro eq
    apply nz
    ext j
    have l := congrFun eq j
    simp only [Pi.neg_apply,Pi.zero_apply] at *
    linarith
  have qr (j) : R (a.flip q j) ↔ ¬R j := by
    unfold R
    rw [a.inv,←neg_sub (a.points (a.flip q j)) (a.points j)]
    rcases move j with h|h <;> simp [h,nu]
  refine ⟨R,qr,fun i nt => ?_⟩
  refine Shift50.representatives left R (a.flip q) (a.flip i) (fun j => proj v (a.points j) i)
    (a.inv q) qr (a.swap q) ?_ (a.same i) (a.swap i) nt
  intro j t
  have h : a.points (a.flip q j) = a.points j + u := (sub_eq_iff_eq_add'.mp t)
  simp only [h,proj,Pi.add_apply,smul_add,sum_add_distrib]
end Flag50.Bad

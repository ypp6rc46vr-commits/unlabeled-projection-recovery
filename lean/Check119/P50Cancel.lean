import Check119.P50Match
import Check119.Q122Threshold
namespace P50
open Tri119
variable {n d m : ℕ} {A : Type}
def Same {J : Type} (X Y : J → A) := ∃ s : Equiv.Perm J,∀ j,X j=Y (s j)
def tail (a : Fin (n+1)) (X : Fin (n+1) → A) := fun j => X ((finSuccEquiv' a).symm (some j))

theorem cancel {X Y : Fin (n+1) → A} (a b : Fin (n+1)) (eq : X a = Y b) :
    Same X Y ↔ Same (tail a X) (tail b Y) := by
  let e := finSuccEquiv' a
  let f := finSuccEquiv' b
  constructor
  · rintro ⟨s,h⟩
    let p := (e.symm.trans s).trans f
    have z (u) : X (e.symm u) = Y (f.symm (p u)) := by simp [p,h]
    refine ⟨p.removeNone,fun j => ?_⟩
    change X (e.symm (some j)) = Y (f.symm (some (p.removeNone j)))
    cases w : p (some j) with
    | some k => rw [Equiv.removeNone_some p ⟨k,w⟩];exact z _
    | none =>
      rw [Equiv.removeNone_none p w,z,w,←z none]
      exact eq.symm
  rintro ⟨s,h⟩
  refine ⟨(e.trans s.optionCongr).trans f.symm,fun j => ?_⟩
  obtain ⟨k,rfl⟩ := e.symm.surjective j
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.optionCongr_apply]
  cases k with
  | none => exact eq
  | some k => exact h k

def works (v : Fin m × Fin d → ℝ) := ∀ X Y : Side 4 d,
    (∀ i,Same (fun a => proj v (X a) i) (fun a => proj v (Y a) i)) → Same X Y

theorem lower (hd : 2 ≤ d) (hm : m < 3*d-2) (v : Fin m × Fin d → ℝ) : ¬works v := by
  intro hw
  apply Q122.lower hd hm v
  intro X Y h
  let pad := fun (Z : Fin 4 → Vec d) (i : Fin 5) => Fin.cases (motive:=fun _ => Vec d) 0 Z i
  have pad_eq (Z) : tail (0 : Fin 5) (pad Z) = Z := by ext j;simp [tail,pad,finSuccEquiv']
  have ok := hw (pad X) (pad Y) (fun i => by
    apply (cancel (X:=fun a => proj v (pad X a) i) (Y:=fun a => proj v (pad Y a) i) 0 0 (by simp [pad])).mpr
    change Same (fun a => proj v (tail 0 (pad X) a) i) (fun a => proj v (tail 0 (pad Y) a) i)
    rw [pad_eq,pad_eq];exact h i)
  have s := (cancel (X:=pad X) (Y:=pad Y) 0 0 (by simp [pad])).mp ok
  rw [pad_eq,pad_eq] at s
  exact s

theorem disjoint (hd : 2 ≤ d) (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (X Y : Side 4 d) (h : ∀ i,Same (fun a => proj v (X a) i) (fun a => proj v (Y a) i))
    (bad : ¬Same X Y) : ∀ a b,X a ≠ Y b := by
  intro a b e
  apply bad
  apply (cancel a b e).mpr
  apply Q122.four hd v alg
  intro i
  exact (cancel (X:=fun a => proj v (X a) i) (Y:=fun a => proj v (Y a) i) a b (by simp [e])).mp (h i)
end P50

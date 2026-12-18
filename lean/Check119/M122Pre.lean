import Check119.M122PreUpper
import Check119.M122PreLinear
namespace M122Pre
open Polynomial

theorem four_curve {D : ℕ} (hd : 1 ≤ D) {x : Fin (3*D+1) → ℝ}
    (ix : AlgebraicIndependent ℚ x)
    {p q : Fin 4 → ℝ[X]} (hp : ∀ i,(p i).natDegree ≤ D) (hq : ∀ i,(q i).natDegree ≤ D)
    (obs : ∀ i, ∃ g : Equiv.Perm (Fin 4), ∀ j,(p j).eval (x i) = (q (g j)).eval (x i)) :
    ∃ g : Equiv.Perm (Fin 4), ∀ j,p j=q (g j) := by
  by_cases e : D = 1
  · subst D
    exact M122Plane.linear ix hp hq obs
  exact upper (by omega) ix hp hq obs

theorem four_multiset {D : ℕ} (hd : 1 ≤ D) {x : Fin (3*D+1) → ℝ}
    (ix : AlgebraicIndependent ℚ x)
    {p q : Fin 4 → ℝ[X]} (hp : ∀ i,(p i).natDegree ≤ D) (hq : ∀ i,(q i).natDegree ≤ D)
    (obs : ∀ i, Finset.univ.val.map (fun j => (p j).eval (x i)) =
      Finset.univ.val.map (fun j => (q j).eval (x i))) :
    Finset.univ.val.map p = Finset.univ.val.map q := by
  classical
  have h (i) : ∃ g : Equiv.Perm (Fin 4), ∀ j,(p j).eval (x i) = (q (g j)).eval (x i) := by
    let u := fun j => (p j).eval (x i)
    let v := fun j => (q j).eval (x i)
    have e (y : ℝ) : Fintype.card {j // u j = y} = Fintype.card {j // v j = y} := by
      have z := congrArg (Multiset.count y) (obs i)
      simpa only [u,v,←Finset.card_def,Multiset.count_map,←Finset.filter_val,eq_comm (a:=y),
        Fintype.card_subtype] using z
    let a (y) := Fintype.equivOfCardEq (e y)
    let g := (Equiv.sigmaFiberEquiv u).symm.trans
      ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv v))
    exact ⟨g,fun j => (a (u j) ⟨j,rfl⟩).property.symm⟩
  obtain ⟨g,hg⟩ := four_curve hd ix hp hq h
  have e : p = q ∘ g := funext hg
  rw [e,←Multiset.map_map]
  have mem : Finset.univ.val.map g = Finset.univ.val := by
    have t : Finset.univ.map g.toEmbedding = Finset.univ := by ext; simp
    exact congrArg Finset.val t
  rw [mem]
end M122Pre
#print axioms M122Pre.four_curve
#print axioms M122Pre.four_multiset

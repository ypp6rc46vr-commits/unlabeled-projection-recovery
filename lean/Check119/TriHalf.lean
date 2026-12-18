import Check119.TriHeavy
namespace Tri119
open Finset TriGeneric119
variable {I : Type} [Fintype I] {d : ℕ}
theorem side_freq (c : I → Color) (b : Bool) (a : Hue) :
    freq (side c b) (fun i => (c i).2) a = (rows c (b,a)).card := by
  simp [freq,rows,side,filter_filter,Prod.ext_iff]

noncomputable def quotient (g : Color) (a : Color) (b : Bool) : E →ₗ[ℝ] ℝ :=
  if a = g then LinearMap.proj b else
    if a.1 ≠ g.1 then line (cross g a.2) else 0

theorem quotient_zero (g a : Color) (v : V) (h : plane a v) (b : Bool) :
    quotient g a b (diff g v) = 0 := by
  unfold quotient
  split
  · subst a;rw [(plane_iff _ _).mp h,map_zero]
  split
  · rename_i ne
    change at3 (delta g v) _ = 0
    rw [at_delta,h _,(coincide g a ne _).mpr rfl,sub_self]
  rfl

theorem half (c : I → Color) (n : Fintype.card I = 2*d) (small : ¬ Heavy c d)
    (g : Color) (l : (side c g.1).card ≤ 2*(rows c g).card) :
    Typical {v : Table I d | Solid c v} := by
  classical
  let s := rows c g
  let o := side c (!g.1)
  let m := d-s.card
  have cap (a : Hue) : s.card + freq o (fun i => (c i).2) a < d := by
    rw [side_freq]
    exact lt_of_not_ge (fun h => small ⟨g,(!g.1,a),by simp,h⟩)
  have len : (side c g.1).card + o.card = 2*d := by
    have z := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset I)) (fun i => (c i).1 = g.1)
    unfold o side
    cases h : g.1 <;> simpa [n,h] using z
  have ds : s.card ≤ d := by have := cap 0;omega
  have len' : 2*m ≤ o.card := by unfold m;change (side c g.1).card ≤ 2*s.card at l;omega
  obtain ⟨t,sub,size⟩ := le_card_iff_exists_subset_card.mp len'
  obtain ⟨f,hf⟩ := pairing t (fun i => (c i).2) m size (by
    intro a
    have lt := cap a
    exact le_trans (show freq t (fun i => (c i).2) a ≤ freq o (fun i => (c i).2) a from
      card_le_card (filter_subset_filter _ sub)) (by unfold m;omega))
  obtain ⟨r,hr⟩ := enumerate s
  let w : I → Fin d → ℝ := fun i => basis (if c i = g then r i else s.card+f i)
  refine (transfer (d:=d) (fun i => quotient g (c i)) ⟨w,?_⟩).mono ?_
  · intro x hx k
    by_cases e : k.val < s.card
    · obtain ⟨i,hi,u⟩ := hr k e
      have z := (mem_filter.mp hi).2
      funext b
      simpa only [w,z,if_true,u,test,quotient,LinearMap.proj_apply] using hx i b
    · obtain ⟨i,hi,j,hj,ir,jr,ne⟩ := hf (k.val-s.card) (by unfold m;omega)
      have p (a) (ha : a ∈ t) (q : f a = k.val-s.card) : at3 (x k) (cross g (c a).2) = 0 := by
        have z : (c a).1 ≠ g.1 := by rw [(mem_filter.mp (sub ha)).2];simp
        have y : c a ≠ g := fun h => z (congrArg Prod.fst h)
        have hh := hx a false
        simp only [w,quotient,if_neg y,if_pos z,q,Nat.add_sub_of_le (not_lt.mp e),test] at hh
        exact hh
      exact funext (two_zero _ _ _ ((distinct g).ne ne) (p i hi ir) (p j hj jr))
  · intro v hv x hx
    refine ⟨g,fun k => (plane_iff _ _).mpr (hv (fun k => diff g (x k)) ?_ k)⟩
    intro i b
    rw [←proj_map]
    exact quotient_zero _ _ _ (hx i) _
end Tri119
#print axioms Tri119.half

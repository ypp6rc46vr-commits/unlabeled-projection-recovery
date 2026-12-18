import Check119.Cyclic122Hits
noncomputable section
namespace Cyclic122
open Polynomial Module Finset
open scoped Classical
variable {A : Family} {T G : Finset ℝ} {l s D : ℕ} {p q u v : Pol}
def barrier (D : ℕ) := D+2*((D+1)/2)

theorem two (preset : Preset A T G) (hd : 2 ≤ D) (ds : l+s ≤ D)
    (m : 3*D+1 ≤ T.card) (f : T.card-G.card < barrier D)
    (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l) (du : u.natDegree ≤ s) (dv : v.natDegree ≤ s)
    (nz : four p q * four u v ≠ 0) (z : ∀ x ∈ T,eval x (four p q * four u v)=0) : False := by
  let B := T.filter fun x => eval x (four p q)=0
  let C := T \ B
  have b : B ⊆ T := filter_subset ..
  have c : C ⊆ T := sdiff_subset
  have p1 := restrict preset b
  have p2 := restrict preset c
  have a := hits p1 dp dq (mul_ne_zero_iff.mp nz).1 (fun x hx => (mem_filter.mp hx).2)
  have y := hits p2 du dv (mul_ne_zero_iff.mp nz).2 (fun x hx => by
    obtain ⟨r,k⟩ := mem_sdiff.mp hx
    have w := z x r
    rw [eval_mul] at w
    exact (mul_eq_zero.mp w).resolve_left (fun e => k (mem_filter.mpr ⟨r,e⟩)))
  have eq : G ∩ C = G \ (G ∩ B) := by
    ext x
    simp only [C,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,fun t => h.2.2 t.2⟩,fun h =>
      ⟨h.1,preset.1 h.1,fun k => h.2 ⟨h.1,k⟩⟩⟩
  have g := card_sdiff_add_card_eq_card (show G ∩ B ⊆ G from inter_subset_left)
  rw [←eq] at g
  have t : C.card+B.card = T.card := card_sdiff_add_card_eq_card b
  have b1 := card_le_card p1.1
  have b2 := card_le_card p2.1
  unfold barrier at f
  rcases a with a|a <;> rcases y with y|y
  · omega
  · have mid : D ≤ 2*s := by omega
    have t : (D+1)/2 ≤ s := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))
    by_cases z : (G ∩ C).card = 0 <;> omega
  · have mid : D ≤ 2*l := by omega
    have t : (D+1)/2 ≤ l := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))
    by_cases z : (G ∩ B).card = 0 <;> omega
  · omega
end Cyclic122
#print axioms Cyclic122.two

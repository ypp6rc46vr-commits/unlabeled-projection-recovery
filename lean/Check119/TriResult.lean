import Check119.TriColored
namespace Tri119
open Finset TriGeneric119 MeasureTheory
variable {I : Type} {d : ℕ}

abbrev Triple (d : ℕ) := Hue → Fin d → ℝ
def Separates (v : Table I d) := ∀ X Y : Triple d,
    (∀ i, ∃ p : Equiv.Perm Hue, ∀ a, proj v (X a) i = proj v (Y (p a)) i) →
    ∃ p : Equiv.Perm Hue, ∀ a, X a = Y (p a)

def center (X : Triple d) (k : Fin d) : E :=
  fun b => 3*X (if b then 1 else 0) k - ∑ a, X a k

theorem read_center (X : Triple d) (a : Hue) (k : Fin d) :
    at3 (center X k) a = 3*X a k - ∑ b, X b k := by
  fin_cases a <;> simp +decide [at3,center,Fin.sum_univ_succ];ring

def pack (X Y : Triple d) (k : Fin d) : V := fun b => if b then center Y k else center X k

theorem total_proj (v : Table I d) (X : Triple d) (i : I) :
    proj v (fun k => ∑ b,X b k) i = ∑ b, proj v (X b) i := by
  simp only [proj,smul_eq_mul,mul_sum]
  exact sum_comm

theorem measure_center (v : Table I d) (X Y : Triple d) (b : Bool) (a : Hue) (i : I) :
    at3 (proj v (pack X Y) i b) a =
    3*proj v ((if b then Y else X) a) i - ∑ j, proj v ((if b then Y else X) j) i := by
  let f : V →ₗ[ℝ] ℝ := (line a).comp (LinearMap.proj b)
  have e (k) : f (pack X Y k) =
      3*(if b then Y else X) a k - ∑ j,(if b then Y else X) j k := by
    cases b
    · exact read_center X a k
    · exact read_center Y a k
  change f (proj v (pack X Y) i) = _
  rw [proj_map,←total_proj]
  simp only [e,proj,smul_eq_mul,mul_sub,sum_sub_distrib,mul_sum]
  exact congrArg (· - _) (sum_congr rfl (fun _ _ => by ring))

theorem lifts [Fintype I] (n : Fintype.card I = 2*d) (v : Table I d)
    (s : Spark v) (u : ∀ c, Solid c v) : Separates v := by
  intro X Y h
  choose p hp using h
  have m (i) : (∑ b, proj v (X b) i) = ∑ b,proj v (Y b) i := by
    simp_rw [hp i]
    exact Equiv.sum_comp (p i) (fun b => proj v (Y b) i)
  have t (k) : (∑ b,X b k) = ∑ b,Y b k := by
    apply sub_eq_zero.mp
    apply s univ (by rw [card_univ,n];omega) (fun k => (∑ b,X b k) - ∑ b,Y b k) _ k
    intro i _
    have e := m i
    rw [←total_proj,←total_proj] at e
    simp only [proj,smul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr e
  choose c hc using fun i => exhaust (p i)
  obtain ⟨g,hg⟩ := u c (pack X Y) (by
    intro i a
    rw [measure_center,measure_center]
    simp only [Bool.false_eq_true,if_false,if_true,hp i a,hc i a,m i])
  refine ⟨Equiv.ofBijective _ (perm_bij g),fun a => ?_⟩
  funext k
  have l := hg k a
  change at3 (center X k) a = at3 (center Y k) (perm g a) at l
  rw [read_center,read_center,t] at l
  exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) (sub_left_inj.mp l)

theorem suffices_2d (d : ℕ) : Typical {v : Table (Fin (2*d)) d | Separates v} :=
  (simultaneous (Fintype.card_fin (2*d))).mono (fun v h => lifts (Fintype.card_fin _) v h.1 h.2)

theorem exists_2d (d : ℕ) : ∃ v : Table (Fin (2*d)) d, Separates v := (suffices_2d d).exists
theorem ae_2d (d : ℕ) : ∀ᵐ v : Table (Fin (2*d)) d ∂volume, Separates v := (suffices_2d d).ae
end Tri119
#print axioms Tri119.suffices_2d
#print axioms Tri119.exists_2d
#print axioms Tri119.ae_2d

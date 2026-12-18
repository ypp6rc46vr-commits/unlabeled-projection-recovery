import Check119.Background
import Mathlib.Tactic.FinCases
namespace Tri119
abbrev Hue := Fin 3
abbrev Color := Bool × Hue
abbrev E := Bool → ℝ
abbrev V := Bool → E

def at3 (x : E) (i : Hue) : ℝ :=
  if i = 0 then x false else if i = 1 then x true else -x false - x true

def perm (g : Color) (i : Hue) : Hue := if g.1 then g.2 - i else g.2 + i

def cross (g : Color) (a : Hue) : Hue := if g.1 then a - g.2 else g.2 - a

theorem coincide : ∀ (g h : Color), h.1 ≠ g.1 → ∀ i,
    perm g i = perm h i ↔ cross g h.2 = i := by decide

theorem distinct : ∀ g : Color, Function.Injective (cross g) := by
  intro g
  unfold cross
  cases g.1 <;> simp [Function.Injective]

theorem single : ∀ (b : Bool) (a i : Hue),
    ∀ g : Color, g.1 = b → perm g i = perm (b,a) i → g = (b,a) := by decide

theorem perm_bij (g : Color) : Function.Bijective (perm g) := by
  apply Finite.injective_iff_bijective.mp
  unfold perm
  cases g.1 <;> simp [Function.Injective]

theorem exhaust (p : Equiv.Perm Hue) : ∃ g : Color, ∀ i, p i = perm g i := by
  have u : ∀ a b c : Hue, a ≠ b → a ≠ c → b ≠ c →
      ∃ g : Color, a = perm g 0 ∧ b = perm g 1 ∧ c = perm g 2 := by decide
  obtain ⟨g,h,i,j⟩ := u (p 0) (p 1) (p 2) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
  exact ⟨g, by intro k;fin_cases k <;> assumption⟩

theorem two_zero (x : E) (i j : Hue) (ne : i ≠ j) (a : at3 x i = 0) (b : at3 x j = 0) :
    ∀ k, x k = 0 := by
  intro k
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp +decide [at3] at a b; cases k <;> linarith

def plane (g : Color) (v : V) := ∀ i, at3 (v false) i = at3 (v true) (perm g i)

def delta (g : Color) (v : V) : E := fun b =>
  v false b - at3 (v true) (perm g (if b then 1 else 0))

theorem at_delta (g : Color) (v : V) (i : Hue) :
    at3 (delta g v) i = at3 (v false) i - at3 (v true) (perm g i) := by
  rcases g with ⟨b,a⟩
  cases b <;> fin_cases a <;> fin_cases i <;> simp +decide [at3,delta] <;> ring

theorem same (b : Bool) (i j : Hue) (ne : i ≠ j) (v : V)
    (a : plane (b,i) v) (c : plane (b,j) v) : ∀ k l, v k l = 0 := by
  have a0 := a 0
  have a1 := a 1
  have c0 := c 0
  have c1 := c 1
  intro k l
  cases b <;> fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp +decide [at3] at a0 a1 c0 c1; cases k <;> cases l <;> linarith

theorem six (x y z : V)
    (a : plane (false,0) x) (b : plane (false,1) y) (c : plane (false,2) z)
    (d : plane (true,0) (x+y)) (e : plane (true,1) (x+z)) (f : plane (true,2) (y+z)) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have eq (g : Color) (v : V) (h : plane g v) :=
    And.intro (h 0) (h 1)
  have r := And.intro (eq _ _ a) (And.intro (eq _ _ b) (And.intro (eq _ _ c)
    (And.intro (eq _ _ d) (And.intro (eq _ _ e) (eq _ _ f)))))
  simp +decide [at3] at r
  refine ⟨?_,?_,?_⟩ <;> funext i j <;> cases i <;> cases j <;> simp only [Pi.zero_apply] <;> linarith only [r]
end Tri119
#print axioms Tri119.exhaust
#print axioms Tri119.at_delta
#print axioms Tri119.two_zero
#print axioms Tri119.same
#print axioms Tri119.six

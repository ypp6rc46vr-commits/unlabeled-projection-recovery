import Check119.Q122CountSpark
namespace Q122Latin
abbrev H := Fin 4
abbrev C := Fin 3
abbrev Tab := H → H → H
def cand : H → C → H → H := ![![![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3]], ![![1, 0, 3, 2], ![1, 2, 3, 0], ![1, 3, 0, 2]], ![![2, 0, 3, 1], ![2, 3, 0, 1], ![2, 3, 1, 0]], ![![3, 0, 1, 2], ![3, 2, 0, 1], ![3, 2, 1, 0]]]
def tab0 : Tab := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
def tab1 : Tab := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]]
def tab2 : Tab := ![![0, 1, 2, 3], ![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2]]
def tab3 : Tab := ![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]]
set_option maxHeartbeats 5000000 in
theorem row_choice : ∀ (i a b c : H), i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
    (i = 0 → a = 1 ∧ b = 2 ∧ c = 3) → (i ≠ 0 → a ≠ 1 ∧ b ≠ 2 ∧ c ≠ 3) →
    ∃ t : C, cand i t 0 = i ∧ cand i t 1 = a ∧ cand i t 2 = b ∧ cand i t 3 = c := by decide

theorem choices : ∀ a b c : C,
    (∀ j, cand 1 a j ≠ cand 2 b j ∧ cand 1 a j ≠ cand 3 c j ∧ cand 2 b j ≠ cand 3 c j) →
    (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=2) := by decide

theorem latin (s : Tab) (r : ∀ i, Function.Injective (s i))
    (c : ∀ j, Function.Injective (fun i => s i j)) (z : ∀ i, s i 0 = i) (u : ∀ j,s 0 j = j) :
    s = tab0 ∨ s = tab1 ∨ s = tab2 ∨ s = tab3 := by
  have get (i : H) : ∃ t : C, s i = cand i t := by
    have b (j : H) (h : i ≠ 0) : s i j ≠ j := by
      intro a;exact h (c j (a.trans (u j).symm))
    have k (j : H) (h : 0 ≠ j) : i ≠ s i j := fun a => h (r i ((z i).trans a))
    obtain ⟨t,h0,h1,h2,h3⟩ := row_choice i (s i 1) (s i 2) (s i 3)
      (k _ (by decide)) (k _ (by decide)) (k _ (by decide))
      ((r i).ne (by decide)) ((r i).ne (by decide)) ((r i).ne (by decide))
      (by rintro rfl;exact ⟨u _,u _,u _⟩) (fun h => ⟨b _ h,b _ h,b _ h⟩)
    refine ⟨t,?_⟩
    funext j;fin_cases j
    · exact (z i).trans h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  obtain ⟨a,ha⟩ := get 1
  obtain ⟨b,hb⟩ := get 2
  obtain ⟨k,hk⟩ := get 3
  have hh := choices a b k (by
    intro j
    rw [←ha,←hb,←hk]
    exact ⟨(c j).ne (by decide : (1:H) ≠ 2),(c j).ne (by decide : (1:H) ≠ 3),(c j).ne (by decide : (2:H) ≠ 3)⟩)
  rcases hh with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · left; funext i j;fin_cases i <;> first | (fin_cases j <;> exact u _) | exact congrFun ha j | exact congrFun hb j | exact congrFun hk j
  · right;left; funext i j;fin_cases i <;> first | (fin_cases j <;> exact u _) | exact congrFun ha j | exact congrFun hb j | exact congrFun hk j
  · right;right;left; funext i j;fin_cases i <;> first | (fin_cases j <;> exact u _) | exact congrFun ha j | exact congrFun hb j | exact congrFun hk j
  · right;right;right; funext i j;fin_cases i <;> first | (fin_cases j <;> exact u _) | exact congrFun ha j | exact congrFun hb j | exact congrFun hk j
end Q122Latin
#print axioms Q122Latin.latin

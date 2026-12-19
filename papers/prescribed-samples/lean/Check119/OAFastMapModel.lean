import Check119.OAFastMapCore
import Check119.OAFastSlot

open OAFastSlot119 OASlots119 OADistance119 Finset
namespace OAFastMap119
variable {I Q D U Z : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] (b : I → Q) (L : Base b D)

/-- Specification only. The implementation never builds the completion sets. -/
def completions (s : Table b D) (i : I) : Finset (Slot (b i)) :=
  compatible (L i) (s i).rem (s i).known

def Good (s : Table b D) := ∀ i, (s i).Valid (L i)

omit [Fintype I] [DecidableEq I] in
theorem good_begin : Good b L (beginTable b L) := fun i => State.Valid.start (L i)

theorem univ_begin :
    Fintype.piFinset (completions b L (beginTable b L)) = univ := by
  have eq : completions b L (beginTable b L) = fun i => univ :=
    funext (fun i => State.start_compatible (L i))
  rw [eq,Fintype.piFinset_univ]

variable {s : Table b D} {e : ImageIndex b} {d : D}

omit [Fintype I] in
theorem good_change (g : Good b L s) (hd : ok b s e d) :
    Good b L (changeAt b s e d) := by
  intro i
  by_cases h : i = e.val.1
  · subst i
    rw [changeAt,dif_pos rfl]
    exact (g _).step hd
  rw [changeAt,dif_neg h]
  exact g i

variable [AddCommGroup D]

abbrev lab (i : I) := extendLabel (b i) (L i)

omit [Fintype I] in
theorem completion_change (he : fresh b s e) (a : D) :
    completions b L (changeAt b s e a) = exposeAt b (lab b L) (completions b L s) e a := by
  funext i
  by_cases h : i = e.val.1
  · subst i
    rw [exposeAt,if_pos rfl,completions,changeAt,dif_pos rfl,State.step_compatible _ _ he]
    simp only [lab,extendLabel,dif_pos e.property,completions]
  rw [exposeAt,if_neg h,completions,changeAt,dif_neg h]
  rfl

theorem part_eq (he : fresh b s e) (a : D) :
    part (observe b (lab b L)) e (Fintype.piFinset (completions b L s)) a =
      Fintype.piFinset (completions b L (changeAt b s e a)) := by
  rw [exposed,completion_change b L he]

theorem ok_iff (g : Good b L s) (he : fresh b s e) (a : D) :
    ok b s e a ↔ (part (observe b (lab b L)) e (Fintype.piFinset (completions b L s)) a).Nonempty := by
  constructor
  · intro ha
    rw [part_eq b L he]
    exact Fintype.piFinset_nonempty.mpr (fun i => (good_change b L g ha i).1)
  rintro ⟨π,hπ⟩
  obtain ⟨hm,eq⟩ := mem_filter.mp hπ
  exact ((g _).allow_iff he).mpr
    ⟨π _,Fintype.mem_piFinset.mp hm _,by simpa only [observe,lab,extendLabel,dif_pos e.property] using eq⟩

variable [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (code : U → I → Q) (mask : Z → I → D) (cols : List I)

omit [Fintype I] [DecidableEq I] [Fintype U] [Fintype Z] [DecidableEq U] in
theorem prob_eq (g : Good b L s) (p : Pair U Z) (i : I)
    (ha : code p.1.1 i ≠ b i) (hc : code p.2.1 i ≠ b i) (ne : code p.1.1 i ≠ code p.2.1 i) :
    prob b code mask s p i =
      chance (completions b L s) (eqAt code mask (lab b L) p) i := by
  rw [prob,dif_pos ⟨ha,hc,ne⟩,chance_slots code b mask L _ p i ha hc]
  exact (g i).prob_eq _ _ _

theorem value_eq (nd : cols.Nodup) (all : ∀ i,i ∈ cols) (g : Good b L s) :
    value b code mask cols s = conditionalValue code b mask (lab b L) (completions b L s) := by
  apply sum_congr rfl
  intro p _
  have eq (i : I) (hi : i ∈ eligible code b p.1.1 p.2.1) :
      prob b code mask s p i = chance (completions b L s) (eqAt code mask (lab b L) p) i := by
    obtain ⟨a,c,ne⟩ := (mem_filter.mp hi).2
    exact prob_eq b L code mask g p i a c ne
  rw [calc_ordered _ _ nd all _ _ _ eq]

end OAFastMap119
#print axioms OAFastMap119.good_change
#print axioms OAFastMap119.ok_iff
#print axioms OAFastMap119.value_eq

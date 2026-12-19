import Check119.OAFastMapModel

open OAFastSlot119 OASlots119 OADistance119 Finset
namespace OAFastMap119
variable {I Q D U Z : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [DecidableEq D] [AddCommGroup D] [Fintype D] [Fintype U] [Fintype Z] [DecidableEq U]
  (b : I → Q) (L : Base b D) (code : U → I → Q) (mask : Z → I → D)
  (cols : List I) (labels : List D)
  (nd : cols.Nodup) (all : ∀ i,i ∈ cols) (al : ∀ a,a ∈ labels)

include nd all al in
theorem pick_minimum {s : Table b D} {e : ImageIndex b} (g : Good b L s) (he : fresh b s e) :
    ∃ d, pick b code mask cols labels s e = some d ∧ ok b s e d ∧
      Minimum (observe b (lab b L)) (cost code b mask (lab b L)) e
        (Fintype.piFinset (completions b L s)) d := by
  obtain ⟨d,hpick,hd,le⟩ := chooseLabel_spec labels al (ok b s e)
    (fun a => value b code mask cols (changeAt b s e a)) ((g _).exists_allow he)
  refine ⟨d,hpick,hd,?_⟩
  apply (minimum_iff code b mask (lab b L) _ e d ((ok_iff b L g he d).mp hd)).mpr
  intro a ha
  have ha' := (ok_iff b L g he a).mpr ha
  rw [← completion_change b L he,← completion_change b L he,
    ← value_eq b L code mask cols nd all (good_change b L g hd),
    ← value_eq b L code mask cols nd all (good_change b L g ha')]
  exact le a ha'

include nd all al in
theorem solve_spec (s : Table b D) (l : List (ImageIndex b)) (g : Good b L s)
    (hl : l.Nodup) (fr : ∀ e ∈ l, fresh b s e) :
    let t := solve b code mask cols labels s l
    Good b L t ∧ (∀ e, fresh b t e ↔ e ∉ l ∧ fresh b s e) ∧
    Greedy (observe b (lab b L)) (cost code b mask (lab b L)) l
      (Fintype.piFinset (completions b L s)) (Fintype.piFinset (completions b L t)) := by
  induction l generalizing s with
  | nil => exact ⟨g,fun e => by simp [solve],rfl⟩
  | cons e l ih =>
    obtain ⟨skip,nodup⟩ := List.nodup_cons.mp hl
    have he := fr e List.mem_cons_self
    obtain ⟨d,hd,okd,hmin⟩ := pick_minimum b L code mask cols labels nd all al g he
    have next (a : ImageIndex b) (ha : a ∈ l) : fresh b (changeAt b s e d) a :=
      (fresh_change b s e a d).mpr ⟨fun eq => skip (eq ▸ ha),fr a (List.mem_cons_of_mem _ ha)⟩
    have eq : solve b code mask cols labels s (e::l) =
        solve b code mask cols labels (changeAt b s e d) l := by
      simp [solve,advance,hd]
    obtain ⟨valid,remaining,run⟩ := ih _ (good_change b L g okd) nodup next
    rw [eq]
    refine ⟨valid,fun a => ?_,d,hmin,?_⟩
    · rw [remaining,fresh_change,List.mem_cons]
      tauto
    rw [part_eq b L he]
    exact run

omit [Fintype D] in
theorem read_eq {s : Table b D} (empty : ∀ e, ¬ fresh b s e)
    {π : ∀ i,Slot (b i)} (h : π ∈ Fintype.piFinset (completions b L s)) :
    read b s = fun i => lab b L i (π i) := by
  funext i x
  by_cases hx : x ≠ b i
  · have eq : L i (π i ⟨x,hx⟩) = (s i).known ⟨x,hx⟩ :=
      (mem_filter.mp (Fintype.mem_piFinset.mp h i)).2 _ (empty ⟨(i,x),hx⟩)
    simp [read,lab,extendLabel,hx,eq]
  simp [read,lab,extendLabel,hx]

end OAFastMap119
#print axioms OAFastMap119.pick_minimum
#print axioms OAFastMap119.solve_spec
#print axioms OAFastMap119.read_eq

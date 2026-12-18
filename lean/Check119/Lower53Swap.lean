import Check119.Three52
set_option maxHeartbeats 1000000
namespace Rainbow53
open Finset Equiv
abbrev C := Fin 3
abbrev J (D : ℕ) := C × Fin D
abbrev P (D : ℕ) := Equiv.Perm (J D)
variable {D : ℕ} [NeZero D] {h : Finset (J D) → ℝ}

def Proper (h : Finset (J D) → ℝ) :=
  ∀ A B : Finset (J D),A.card=D → B.card=D → D ≤ (A ∩ B).card+1 →
    (∃ x ∈ A,x ∉ B) → h A≠h B

def block (p : P D) (a : C) := univ.image (fun i => p (a,i))

omit [NeZero D] in
theorem size (p : P D) (a : C) : (block p a).card=D := by
  unfold block
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd (p.injective e)),card_univ,Fintype.card_fin]

omit [NeZero D] in
theorem inside (p : P D) (a b : C) (i : Fin D) : p (a,i) ∈ block p b ↔ a=b := by
  simp [block,eq_comm]

def slot (b c : C) (t : Option (Fin D)) : J D :=
  match t with
  | none => (b,0)
  | some i => (c,i)

def turn (b c : C) (t : Option (Fin D)) (p : P D) := p * Equiv.swap (b,0) (slot b c t)
theorem start (p : P D) (b c : C) (t : Option (Fin D)) :
    turn b c t p (b,0)=p (slot b c t) := by simp [turn]
theorem unchanged (p : P D) (b c a : C) (t : Option (Fin D)) (ac : a≠c)
    (i : Fin D) (no : (a,i)≠(b,(0:Fin D))) : turn b c t p (a,i)=p (a,i) := by
  have q : (a,i)≠slot b c t := by cases t <;> simp_all [slot]
  simp [turn,swap_apply_def,no,q]
theorem fixed (p : P D) (b c a : C) (t : Option (Fin D)) (ab : a≠b) (ac : a≠c) :
    block (turn b c t p) a=block p a :=
  Finset.image_congr (fun i _ => unchanged p b c a t ac i (by simp [ab]))

theorem varying (pr : Proper h) (p : P D) {b c : C} (bc : b≠c) :
    Function.Injective (fun t => h (block (turn b c t p) b)) := by
  intro u v eq
  by_contra ne
  apply pr _ _ (size (turn b c u p) b) (size (turn b c v p) b) _ _ eq
  · let S := (univ.erase (0:Fin D)).image (fun i => p (b,i))
    have card : S.card=D-1 := by
      unfold S
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd (p.injective e)),
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have sub (t) : S ⊆ block (turn b c t p) b := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [←unchanged p b c b t bc i (by simp [(mem_erase.mp hi).1])]
      exact (inside _ _ _ _).mpr rfl
    have := card_le_card (subset_inter (sub u) (sub v));omega
  refine ⟨p (slot b c u),by rw [←start];exact (inside _ _ _ _).mpr rfl,?_⟩
  intro mem
  obtain ⟨i,_,e⟩ := mem_image.mp mem
  by_cases hi : i=0
  · subst i
    rw [start] at e
    have := p.injective e
    cases u <;> cases v <;> simp_all [slot,Ne.symm bc]
  rw [unchanged p b c b v bc i (by simp [hi])] at e
  have := p.injective e
  cases u <;> simp_all [slot]

theorem cross (pr : Proper h) (p : P D) {b c : C} (bc : b≠c)
    (two : D=2) (j : Fin D) :
    h (block (turn b c (some j) p) b) ≠ h (block p c) := by
  apply pr _ _ (size _ _) (size _ _)
  · have l : 0 < (block (turn b c (some j) p) b ∩ block p c).card := by
      apply card_pos.mpr
      refine ⟨p (c,j),mem_inter.mpr ⟨?_,(inside _ _ _ _).mpr rfl⟩⟩
      rw [show p (c,j)=turn b c (some j) p (b,0) from (start p b c (some j)).symm]
      exact (inside _ _ _ _).mpr rfl
    omega
  let i : Fin D := ⟨1,by omega⟩
  have hi : i≠0 := by simp [i,Fin.ext_iff]
  refine ⟨p (b,i),?_,by simp [inside,bc]⟩
  rw [←unchanged p b c b (some j) bc i (by simp [hi])]
  exact (inside _ _ _ _).mpr rfl
end Rainbow53

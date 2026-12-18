import Check119.Hept52Far
set_option maxHeartbeats 900000
namespace Pack52
open Finset Equiv Equiv.Perm
abbrev Lbl := Fin 7
abbrev R := Equiv.Perm Lbl
def moves (p q : R) := univ.filter (fun x => p x ≠ q x)

theorem left (p q r : R) : moves (r*p) (r*q)=moves p q := by
  ext x;simp [moves]

theorem only (p : R) : moves p 1=p.support := by ext;simp [moves]

theorem overlap {p q : R} (d : (moves p q).card ≤ 4) :
    p.support.card + q.support.card ≤ 4 + 2*(p.support ∩ q.support).card ∧
    (p.support.card + q.support.card > 4 + (p.support ∩ q.support).card →
      2 ≤ (p.support ∩ q.support).card) ∧
    (p.support.card + q.support.card = 4 + 2*(p.support ∩ q.support).card →
      ∀ x ∈ p.support ∩ q.support,p x=q x) := by
  let A := p.support ∩ q.support
  let B := p.support ∪ q.support
  let C := moves p q
  have eq : B.card + A.card = p.support.card + q.support.card := card_union_add_card_inter _ _
  have sub : B ⊆ A ∪ C := by
    intro x h
    simp [B] at h
    simp [A,C,moves]
    grind
  have u := card_le_card sub
  have v : (A ∪ C).card + (A ∩ C).card = A.card + C.card := card_union_add_card_inter _ _
  change C.card ≤ 4 at d
  change _ ≤ 4 + 2*A.card ∧ (_ > 4 + A.card → 2 ≤ A.card) ∧ (_ = 4+2*A.card → ∀ x ∈ A,p x=q x)
  refine ⟨by omega,?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ : ∃ x,x ∈ B ∧ x ∉ C := by
      by_contra! no
      have := card_le_card (show B ⊆ C from fun x h => no x h)
      omega
    have t : p x=q x := by simpa [C,moves] using hx.2
    have ha : x ∈ A := (mem_union.mp (sub hx.1)).resolve_right hx.2
    have w : p x ∈ A := mem_inter.mpr ⟨apply_mem_support.mpr (mem_inter.mp ha).1,
      by rw [t];exact apply_mem_support.mpr (mem_inter.mp ha).2⟩
    exact one_lt_card_iff_nontrivial.mpr ⟨p x,w,x,ha,mem_support.mp (mem_inter.mp ha).1⟩
  intro h x hx
  by_contra ne
  have := card_pos.mpr (show (A ∩ C).Nonempty from ⟨x,mem_inter.mpr ⟨hx,by simp [C,moves,ne]⟩⟩)
  omega

theorem center {p q : R} (d : (moves p q).card ≤ 4) (a : 3 ≤ p.support.card)
    (b : p.support.card ≤ 4) (c : q.support.card ≤ p.support.card)
    (many : 2 ≤ (q.support \ p.support).card) :
    ∃ h : R,h.support.card=2 ∧ (h⁻¹*p).support.card=2 ∧ (h⁻¹*q).support.card=2 ∧
      Disjoint h.support (h⁻¹*p).support ∧ Disjoint h.support (h⁻¹*q).support ∧
      Disjoint (h⁻¹*p).support (h⁻¹*q).support := by
  obtain ⟨u,v,w⟩ := overlap d
  have sz := card_sdiff_add_card_inter q.support p.support
  rw [inter_comm] at sz
  have two : (p.support ∩ q.support).card=2 := by omega
  have t := w (by omega)
  let A := p.support ∩ q.support
  let f (x : Lbl) := if x ∈ A then p x else x
  have into {x} (hx : x ∈ A) : p x ∈ A :=
    mem_inter.mpr ⟨apply_mem_support.mpr (mem_inter.mp hx).1,
      by rw [t x hx];exact apply_mem_support.mpr (mem_inter.mp hx).2⟩
  have inj : Function.Injective f := by
    intro x y e
    unfold f at e
    split at e <;> split at e
    · exact p.injective e
    · subst y; exact False.elim (by apply_assumption;apply into;assumption)
    · subst x; exact False.elim (by apply_assumption;apply into;assumption)
    · exact e
  let h : R := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have h0 : h.support=A := by
    ext x
    rw [mem_support]
    change f x≠x ↔ _
    by_cases hx : x ∈ A
    · simp [f,hx,mem_support.mp (mem_inter.mp hx).1]
    simp [f,hx]
  have hp : (h⁻¹*p).support=p.support \ q.support := by
    ext x
    simp only [mem_support,mul_apply,mem_sdiff]
    rw [show ∀ z,h⁻¹ z≠x ↔ z≠h x from fun z => not_congr h.symm_apply_eq]
    change p x ≠ f x ↔ _
    simp [f,A];grind
  have hq : (h⁻¹*q).support=q.support \ p.support := by
    ext x
    simp only [mem_support,mul_apply,mem_sdiff]
    rw [show ∀ z,h⁻¹ z≠x ↔ z≠h x from fun z => not_congr h.symm_apply_eq]
    change q x ≠ f x ↔ _
    by_cases hx : x ∈ A
    · rw [show f x=p x by simp [f,hx],t x hx]
      simp
    have := show ¬(p x≠x ∧ q x≠x) by simpa [A] using hx
    simp [f,hx];tauto
  refine ⟨h,?_⟩
  rw [hp,hq,h0]
  have := card_sdiff_add_card_inter p.support q.support
  unfold A
  refine ⟨two,by omega,by omega,?_,?_,?_⟩ <;> simp only [disjoint_left,mem_inter,mem_sdiff] <;> tauto
end Pack52

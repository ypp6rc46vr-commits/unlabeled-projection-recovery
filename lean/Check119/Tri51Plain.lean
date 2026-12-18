import Check119.Tri51Group
namespace Tri51
open P50 F51 Iso51 Small51 Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

def Contacts (J : Type) [Fintype J] := ∀ (A : Sub) (f : J → Perm 4), base ≤ A → perp A=A → count A=5 →
  (∀ i,count (A ⊓ L (f i))=3) →
  Function.Injective (fun i => A ⊓ L (f i)) →
  (∀ i j k,i≠j → i≠k → j≠k → 5 ≤ count ((A⊓L (f i)) ⊔ (A⊓L (f j)) ⊔ (A⊓L (f k)))) →
  4 ≤ Fintype.card J → (∀ a b,(univ.filter fun i => f i a=b).card ≤ 2) →
  Price A 3 ∧ (7 ≤ Fintype.card J → Price A 2)

theorem Config.plain (c : Config v X Y σ) (p : ∀ i,rank X Y (σ i)=2)
    (cert : ∀ S : Finset I, Contacts S) : False := by
  obtain ⟨o,big⟩ := c.group
  let A := O X Y (σ o)
  let S := univ.filter fun i => O X Y (σ i)=A
  have eq (i : S) : O X Y (σ i)=A := (mem_filter.mp i.property).2
  have contact (i : S) : count (A ⊓ L (σ i))=3 := by
    rw [←eq i,c.intersection]
    have := count_dual X Y (σ i)
    have := p i
    omega
  have general' (i j k : S) (u : i≠j) (w : i≠k) (t : j≠k) :
      5 ≤ count ((A ⊓ L (σ i)) ⊔ (A ⊓ L (σ j)) ⊔ (A ⊓ L (σ k))) :=
    c.general (o:=o) (eq i) (fun e => u (Subtype.ext e)) (fun e => w (Subtype.ext e)) (fun e => t (Subtype.ext e))
  have b : base ≤ A := (bm X Y).trans le_sup_left
  have m : M X Y ≤ A := le_sup_left
  have size : count A=5 := c.five _
  have dist : Function.Injective (fun i : S => A ⊓ L (σ i)) := by
    intro i j e
    by_contra ne
    have ij : i.val≠j.val := fun t => ne (Subtype.ext t)
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < ({i.val,j.val}ᶜ : Finset I).card by
      rw [card_compl,c.seven];simp [ij])
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hk
    have q : Q X Y (σ i)=Q X Y (σ j) := by
      have t := congrArg (fun D : F51.Sub => M X Y ⊓ D) e
      dsimp only at t
      rw [←inf_assoc,inf_eq_left.mpr m,←inf_assoc,inf_eq_left.mpr m] at t
      exact t
    have w := c.full i.val j.val k ij (Ne.symm hk.1) (Ne.symm hk.2)
    rw [q,sup_idem] at w
    have u := Low51.mm (Q X Y (σ j)) (Q X Y (σ k))
    rw [w,c.four] at u
    have len (l : I) : count (Q X Y (σ l))=2 := by
      have := qd c.cx Y (σ l);have := c.rank3;have := p l;omega
    have h : 1 ≤ count (Q X Y (σ j) ⊓ Q X Y (σ k)) :=
      base_dim.ge.trans (F51.mono (le_inf (bq X Y (σ j)) (bq X Y (σ k))))
    have := len j;have := len k;omega
  obtain ⟨lo,hi⟩ := cert S A (fun i => σ i) b (c.self _) size contact dist general'
    (by rw [Fintype.card_coe];exact big) (c.edges (Function.Embedding.subtype _))
  have sm : Price (M X Y) 5 := by
    by_cases e : ∀ i,O X Y (σ i)=A
    · obtain ⟨E,g,t⟩ := hi (by simp [S,e,c.seven])
      obtain ⟨F,_,z,f⟩ := (base_gen E).grow g (bm X Y) m t
      change Algebra.trdeg ℚ F ≤ ((2+(count (M X Y)-count base)*(count A-count (M X Y)):ℕ):Cardinal) at z
      rw [c.four,show count base=1 from base_dim,size] at z
      exact ⟨F,f,z⟩
    push Not at e
    obtain ⟨i,ne⟩ := e
    obtain ⟨E,g,t⟩ := lo
    have q : Gen E (Q X Y (σ i)) := by rw [←c.off_group (i:=o) ne];exact g.inf (L_gen _ _)
    have len : count (Q X Y (σ i))=2 := by have := qd c.cx Y (σ i);have := c.rank3;have := p i;omega
    obtain ⟨F,_,z,f⟩ := q.grow g inf_le_left m t
    change Algebra.trdeg ℚ F ≤ ((3+(count (M X Y)-count (Q X Y (σ i)))*(count A-count (M X Y)):ℕ):Cardinal) at z
    rw [c.four,len,size] at z
    exact ⟨F,f,z⟩
  obtain ⟨E,g,t⟩ := sm
  have u := perp_gen g
  unfold M at u
  rw [reverse] at u
  apply c.impossible (t:=5) ⟨E,u,t⟩
  simp [p]
end Tri51

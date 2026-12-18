import Check119.HexTri52Base
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
namespace HexTri52
open P50 Hex52 Module Submodule Algebra
noncomputable section
variable {H A B C : Sub} {g h l : Perm 4} {t u : ℕ}

theorem direct (f : Frame A B C H) (outside : ¬ A ≤ H ⊔ C) : Cert H := by
  let Q := H ⊓ A
  let R := H ⊓ B
  let J := Q ⊓ R
  let P := Q ⊔ R
  let D := R ⊔ C
  let S := Q ⊓ D
  let Z := A ⊓ D
  have ph : P ≤ H := sup_le inf_le_left inf_le_left
  have ja : J ≤ A ⊓ B := inf_le_inf inf_le_right inf_le_right
  have bj : base ≤ J := le_inf (le_inf f.bh f.ba) (le_inf f.bh f.bb)
  have js : J ≤ S := inf_le_inf le_rfl le_sup_left
  have sz : S ≤ Z := inf_le_inf inf_le_right le_rfl
  have n : count Q=4 := f.q
  have m : count R=4 := f.r
  have join : count P + count J = 8 := by
    have := mm Q R
    rwa [n,m] at this
  have lo : 2 ≤ count J := by
    have := (Hex52.mono ph).trans_eq f.h;omega
  have hi := (Hex52.mono ja).trans_eq f.ab
  have top := (Hex52.mono (show S ≤ Q from inf_le_left)).trans_eq n
  have small : count Z ≤ count S + 1 := by
    have incl : Q ⊔ Z ≤ H ⊔ C :=
      sup_le (inf_le_left.trans le_sup_left) (inf_le_right.trans (sup_le_sup inf_le_left le_rfl))
    have lt : Q ⊔ Z < A := lt_of_le_not_ge (sup_le inf_le_right inf_le_left)
      (fun e => outside (e.trans incl))
    have h := (show count (Q ⊔ Z)<count A from finrank_lt_finrank_of_lt lt).trans_eq f.a
    have p := Hex52.mono (show Q ⊓ Z ≤ S from inf_le_inf le_rfl inf_le_right)
    have := mm Q Z
    omega
  have eq : count (P ⊔ C)+count S = 4 + count D := by
    unfold P
    rw [sup_assoc]
    exact (mm Q D).trans (by rw [n])
  have space : count D + 4 ≤ 8 + count S := by
    have := mm H C
    rw [f.h,f.c,f.f] at this
    have := Hex52.mono (sup_le_sup ph (le_refl C))
    omega
  obtain ⟨U,gu,ru,b6,exp⟩ := first f
  obtain ⟨E,hE⟩ := Q122.rational_field
  obtain ⟨E₁,_,t₁,g₁⟩ := step (base_gen E) ((f.ag E).inf (f.bg E)) bj ja hE
  obtain ⟨E₂,l₂,t₂,g₂⟩ := step g₁ (gu E₁) (show J ≤ R from inf_le_right) ru t₁
  have gz : Gen E₂ Z := (f.ag E₂).inf (g₂.sup (f.cg E₂))
  obtain ⟨E₃,l₃,t₃,g₃⟩ := step (g₁.mono l₂) gz js sz t₂
  obtain ⟨E₄,l₄,t₄,g₄⟩ := step g₃ (f.ag E₃) (show S ≤ Q from inf_le_left) inf_le_right t₃
  have gp : Gen E₄ P := g₄.sup (g₂.mono (l₃.trans l₄))
  obtain ⟨V,gv,hv,v11,cut⟩ := last f gp ph
  obtain ⟨F,_,costF,gen⟩ := step gp gv ph hv t₄
  refine ⟨F,gen,costF.trans (Nat.cast_le.mpr ?_)⟩
  rw [show count base=1 from base_dim,f.ab,m,n,f.a,f.h]
  exact budget (d:=count D) lo hi join b6 exp (Hex52.mono js) top small v11 space (by omega)

theorem triple (f : Frame A B C H) : Cert H := by
  by_cases a : A ≤ H ⊔ C
  · apply direct (swap f)
    intro b
    have := Hex52.mono (sup_le a b)
    have m := mm A B
    have n := mm H C
    rw [f.a,f.b,f.ab] at m
    rw [f.h,f.c,f.f] at n
    omega
  exact direct f a

theorem distinct {g h : Perm 5} (ne : g≠h) : count (L g ⊓ L h) ≤ 5 := by
  by_contra! n
  have e : count (L g) = 6 := dimL g
  have t : L g ⊓ L h = L g := eq_of_le_of_finrank_le inf_le_left (e.le.trans n)
  have sub := inf_eq_left.mp t
  apply ne
  apply Equiv.ext; intro i
  have w := (graph h _).mp (sub (show emb g (one i) ∈ L g from ⟨one i,rfl⟩)) i
  change one i i=one i (g.symm (h i)) at w
  by_contra bad
  have b : g.symm (h i)≠i := fun a => bad (g.symm_apply_eq.mp a).symm
  simp [Hex52.one,b] at w

variable {d : ℕ} {X Y : Side 5 d}
theorem actual (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=5)
    (g h l : P50.Perm 5) (gl : g≠l) (hl : h≠l) (ab : count (L g ⊓ L h)=3)
    (a : P50.rank X Y g=2) (b : P50.rank X Y h=2) (c : P50.rank X Y l=2) :
    ∃ E : FieldQ, Gen E (K X Y) ∧ trdeg ℚ E ≤ ((8:ℕ):Cardinal) := by
  apply triple (A:=L g) (B:=L h) (C:=L l)
  refine ⟨fun E => L_gen E _,fun E => L_gen E _,fun E => L_gen E _,
    base_L _,base_L _,base_K cx cy,inf_le_right,dimL _,dimL _,dimL _,?_,?_,?_,?_,ab,
    distinct gl,distinct hl⟩
  · have e : dim X Y + count (K X Y)=11 := dimK X Y cx
    omega
  · have e : P50.rank X Y g + count (K X Y ⊓ L g)=6 := intersect X Y g
    omega
  · have e : P50.rank X Y h + count (K X Y ⊓ L h)=6 := intersect X Y h
    omega
  have e : P50.rank X Y l + count (K X Y ⊓ L l)=6 := intersect X Y l
  omega

end
end HexTri52
#print axioms HexTri52.direct
#print axioms HexTri52.triple
#print axioms HexTri52.distinct
#print axioms HexTri52.actual

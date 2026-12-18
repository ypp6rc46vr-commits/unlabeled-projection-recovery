import Check119.HeptTri52Dim
import Check119.HeptTri52Orth
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
namespace HeptTri52
open Hept52 P50 Module Submodule Algebra
noncomputable section
variable {A B C H D : Hept52.Sub}

theorem direct (f : Frame A B C H) (ord : count (A ⊓ (H ⊔ C)) ≤ count (B ⊓ (H ⊔ C))) :
    Cert H (price (count (A ⊓ B)) (count (A ⊓ B ⊓ C))) := by
  let Q := H ⊓ A
  let R := H ⊓ B
  let J := Q ⊓ R
  let P := Q ⊔ R
  let U := J ⊔ C
  let D := R ⊔ C
  have ph : P ≤ H := sup_le inf_le_left inf_le_left
  have ja : J ≤ A ⊓ B := inf_le_inf inf_le_right inf_le_right
  have bj : base ≤ J := le_inf (le_inf f.bh f.ba) (le_inf f.bh f.bb)
  obtain ⟨E,t⟩ := Q122.rational_field
  obtain ⟨E₁,_,t₁,g₁⟩ := step (base_gen E) ((f.ag E).inf (f.bg E)) bj ja t
  have gu : Gen E₁ U := g₁.sup (f.cg E₁)
  obtain ⟨E₂,l₂,t₂,g₂⟩ := step g₁ ((f.bg E₁).inf gu)
    (show J ≤ R ⊓ U from le_inf inf_le_right le_sup_left) (inf_le_inf inf_le_right le_rfl) t₁
  obtain ⟨E₃,l₃,t₃,g₃⟩ := step g₂ (f.bg E₂) (show R ⊓ U ≤ R from inf_le_left) inf_le_right t₂
  have gd : Gen E₃ D := g₃.sup (f.cg E₃)
  obtain ⟨E₄,l₄,t₄,g₄⟩ := step (g₁.mono (l₂.trans l₃)) ((f.ag E₃).inf gd)
    (show J ≤ Q ⊓ D from le_inf inf_le_left (inf_le_right.trans le_sup_left))
    (inf_le_inf inf_le_right le_rfl) t₃
  obtain ⟨E₅,l₅,t₅,g₅⟩ := step g₄ (f.ag E₄) (show Q ⊓ D ≤ Q from inf_le_left) inf_le_right t₄
  have gp : Gen E₅ P := g₅.sup (g₃.mono (l₄.trans l₅))
  obtain ⟨V,gv,hv,v13,cut⟩ := last f gp ph
  obtain ⟨F,_,costF,gen⟩ := step gp gv ph hv t₅
  rw [show count base=1 from base_dim] at costF
  exact ⟨F,gen,costF.trans (Nat.cast_le.mpr (budget_fit f ord v13 cut))⟩

theorem triple (f : Frame A B C H) : Cert H (price (count (A ⊓ B)) (count (A ⊓ B ⊓ C))) := by
  rcases le_total (count (A ⊓ (H ⊔ C))) (count (B ⊓ (H ⊔ C))) with h|h
  · exact direct f h
  rw [inf_comm A B]
  exact direct (swap f) h

theorem distinct {g h : Perm 6} (ne : g≠h) : count (L g ⊓ L h) ≤ 6 := by
  by_contra! n
  have e : count (L g) = 7 := dimL g
  have t : L g ⊓ L h = L g := eq_of_le_of_finrank_le inf_le_left (e.le.trans n)
  have sub := inf_eq_left.mp t
  apply ne
  apply Equiv.ext; intro i
  have w := (graph h _).mp (sub (show emb g (one i) ∈ L g from ⟨one i,rfl⟩)) i
  change one i i=one i (g.symm (h i)) at w
  by_contra bad
  have b : g.symm (h i)≠i := fun a => bad (g.symm_apply_eq.mp a).symm
  simp [Hept52.one,b] at w

variable {d : ℕ} {X Y : Side 6 d}

theorem model (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=6)
    (g h l : P50.Perm 6) (gl : g≠l) (hl : h≠l)
    (lo : 3 ≤ count (L g ⊓ L h)) (hi : count (L g ⊓ L h) ≤ 4)
    (a : P50.rank X Y g=2) (b : P50.rank X Y h=2) (c : P50.rank X Y l=2) :
    Cert (K X Y) (price (count (L g ⊓ L h)) (count (L g ⊓ L h ⊓ L l))) := by
  apply triple (A:=L g) (B:=L h) (C:=L l)
  refine ⟨fun E => L_gen E _,fun E => L_gen E _,fun E => L_gen E _,
    base_L _,base_L _,base_K cx cy,inf_le_right,dimL _,dimL _,dimL _,?_,?_,?_,?_,lo,hi,
    orth g h l,distinct gl,distinct hl⟩
  · have e : dim X Y + count (K X Y)=13 := dimK X Y cx
    omega
  · have e : P50.rank X Y g + count (K X Y ⊓ L g)=7 := intersect X Y g
    omega
  · have e : P50.rank X Y h + count (K X Y ⊓ L h)=7 := intersect X Y h
    omega
  have e : P50.rank X Y l + count (K X Y ⊓ L l)=7 := intersect X Y l
  omega

theorem actual (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=6)
    (g h l : P50.Perm 6) (gl : g≠l) (hl : h≠l) (ab : count (L g ⊓ L h)=3)
    (a : P50.rank X Y g=2) (b : P50.rank X Y h=2) (c : P50.rank X Y l=2) :
    ∃ E : FieldQ, Gen E (K X Y) ∧ trdeg ℚ E ≤ ((6:ℕ):Cardinal) := by
  have q := model cx cy r g h l gl hl ab.ge (by omega) a b c
  rwa [price,if_pos (Or.inl ab)] at q

theorem near (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=6)
    (g h l : P50.Perm 6) (gl : g≠l) (hl : h≠l) (ab : count (L g ⊓ L h)=4)
    (a : P50.rank X Y g=2) (b : P50.rank X Y h=2) (c : P50.rank X Y l=2) :
    ∃ E : FieldQ, Gen E (K X Y) ∧ trdeg ℚ E ≤ ((9:ℕ):Cardinal) := by
  obtain ⟨E,u,v⟩ := model cx cy r g h l gl hl (by omega) ab.le a b c
  exact ⟨E,u,v.trans (Nat.cast_le.mpr (by unfold price;split <;> decide))⟩

theorem small (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=6)
    (g h l : P50.Perm 6) (gl : g≠l) (hl : h≠l) (ab : count (L g ⊓ L h)=4)
    (a : P50.rank X Y g=2) (b : P50.rank X Y h=2) (c : P50.rank X Y l=2)
    (n : count (L g ⊓ L h ⊓ L l)≤2) :
    ∃ E : FieldQ, Gen E (K X Y) ∧ trdeg ℚ E ≤ ((6:ℕ):Cardinal) := by
  have q := model cx cy r g h l gl hl (by omega) ab.le a b c
  rwa [price,if_pos (Or.inr n)] at q

end
end HeptTri52
#print axioms HeptTri52.direct
#print axioms HeptTri52.triple
#print axioms HeptTri52.distinct
#print axioms HeptTri52.model
#print axioms HeptTri52.actual
#print axioms HeptTri52.near
#print axioms HeptTri52.small

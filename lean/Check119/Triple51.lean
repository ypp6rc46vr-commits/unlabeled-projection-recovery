import Check119.Triple51Line
import Check119.F51Price
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Triple51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B C H : Sub}

theorem triple (s : Frame A B C H)
    (range : (count (A⊓B)=1 ∧ count (A⊓C)≤4 ∧ count (B⊓C)≤4) ∨
      (count (A⊓B)=2 ∧ count (A⊓C)=2 ∧ count (B⊓C)≤3)) : Cert H := by
  have qr : 1 ≤ count ((H⊓A)⊓(H⊓B)) := base_count.ge.trans
    (F51.mono (le_inf (le_inf s.bh s.ba) (le_inf s.bh s.bb)))
  have qt : 1 ≤ count ((H⊓A)⊓(H⊓C)) := base_count.ge.trans
    (F51.mono (le_inf (le_inf s.bh s.ba) (le_inf s.bh s.bc)))
  have hi : count ((H⊓A)⊓(H⊓B)) ≤ count (A⊓B) := F51.mono (inf_le_inf inf_le_right inf_le_right)
  have up : count ((H⊓A)⊓(H⊓C)) ≤ count (A⊓C) := F51.mono (inf_le_inf inf_le_right inf_le_right)
  rcases range with ⟨e,b,c⟩|⟨e,b,c⟩
  · by_cases z : count (A⊓C)≤count (B⊓C)
    · exact direct s (Or.inl ⟨e,z,c⟩) (by omega)
    exact direct (swap s) (Or.inl ⟨by rw [inf_comm,e],by omega,b⟩)
      (by rw [inf_comm];omega)
  by_cases q : count ((H⊓A)⊓(H⊓B)) = 1
  · exact direct s (Or.inr ⟨e,b,c⟩) q
  by_cases u : count ((H⊓A)⊓(H⊓C)) = 1
  · exact direct (permute s) (Or.inr ⟨b,e,by rw [inf_comm];exact c⟩) u
  exact line s e b c (by omega) (by omega)

abbrev meet (g h : P50.Perm 4) := count (L g ⊓ L h)

theorem parity (g h : P50.Perm 4) :
    Equiv.Perm.sign (g⁻¹*h) = (-1:ℤˣ)^(5+meet g h) := by
  let p := g⁻¹*h
  have q : meet g h = p.cycleType.card + (P50Perm.fixed p).card := P50Perm.dim_five _ _
  have e := P50Perm.fixed_size p
  change Equiv.Perm.sign p = _
  rw [Equiv.Perm.sign_of_cycleType,q,show 5+(p.cycleType.card+(P50Perm.fixed p).card) =
    p.cycleType.sum + p.cycleType.card + 2*(P50Perm.fixed p).card by omega,
      pow_add _ _ (2*(P50Perm.fixed p).card),pow_mul]
  simp

theorem factor (g h l : P50.Perm 4) : Equiv.Perm.sign (g⁻¹*l) =
    Equiv.Perm.sign (g⁻¹*h) * Equiv.Perm.sign (h⁻¹*l) := by
  rw [←map_mul,mul_assoc,mul_inv_cancel_left]

theorem remaining {g h l : P50.Perm 4} (x : meet g h=2) (y : meet g l=2) (hl : h≠l) :
    meet h l ≤ 3 := by
  have z : meet h l ≤ 4 := F51.distinct hl
  have p := factor g h l
  by_contra! t
  rw [parity,parity,parity,x,y,show meet h l=4 by omega] at p
  exact (by decide : ¬(-1:ℤˣ)^(5+2)=(-1:ℤˣ)^(5+2)*(-1:ℤˣ)^(5+4)) p

variable {d : ℕ} {X Y : Side 4 d} {g h l : P50.Perm 4}

theorem actual (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=4)
    (q : P50.rank X Y g=2) (p : P50.rank X Y h=2) (t : P50.rank X Y l=2)
    (gl : g≠l) (hl : h≠l)
    (types : meet g h = 1 ∨ (meet g h=2 ∧ meet g l=2)) : Cert (K X Y) := by
  have s : Frame (L g) (L h) (L l) (K X Y) := by
    refine ⟨fun E => L_gen E g,fun E => L_gen E h,fun E => L_gen E l,
      base_L _,base_L _,base_L _,base_K cx cy,inf_le_right,dimL _,dimL _,dimL _,?_,?_,?_,?_⟩
    · have e : dim X Y + count (K X Y)=9 := dimK X Y cx
      omega
    · have e : P50.rank X Y g + count (K X Y ⊓ L g)=5 := intersect X Y g
      omega
    · have e : P50.rank X Y h + count (K X Y ⊓ L h)=5 := intersect X Y h
      omega
    · have e : P50.rank X Y l + count (K X Y ⊓ L l)=5 := intersect X Y l
      omega
  apply triple s
  rcases types with a|⟨a,b⟩
  · exact Or.inl ⟨a,F51.distinct gl,F51.distinct hl⟩
  exact Or.inr ⟨a,b,remaining a b hl⟩

end
end Triple51
#print axioms Triple51.triple
#print axioms Triple51.parity
#print axioms Triple51.factor
#print axioms Triple51.remaining
#print axioms Triple51.actual

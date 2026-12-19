import Check119.StocPuncture
namespace JointSplit119
variable {a b : ℕ}

def residue (cop : a.Coprime b) (F : ℕ) : ℕ :=
  (((↑((ZMod.unitOfCoprime a cop)⁻¹) : ZMod b) * F)).val

theorem residue_spec (cop : a.Coprime b) (hb : 0 < b) (F : ℕ) :
    residue cop F < b ∧ a * residue cop F ≡ F [MOD b] := by
  letI : NeZero b := ⟨hb.ne'⟩
  constructor
  · exact ZMod.val_lt _
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold residue
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,
      ← ZMod.coe_unitOfCoprime a cop,Units.mul_inv,one_mul]

def split (cop : a.Coprime b) (L k : ℕ) :=
  let F := k - L*(a+b)
  let x := residue cop F
  (L+x,L+(F-a*x)/b)

theorem point (cop : a.Coprime b) (ha : 0 < a) (hb : 0 < b) (F : ℕ)
    (hf : (a-1)*(b-1) ≤ F) :
    let x := residue cop F
    a*x + b*((F-a*x)/b) = F := by
  intro x
  obtain ⟨hx,hc⟩ := residue_spec cop hb F
  change x < b at hx
  change a*x ≡ F [MOD b] at hc
  have le : a*x ≤ F := by
    by_contra! g
    have d := (Nat.modEq_iff_dvd' g.le).mp hc.symm
    have l := Nat.le_of_dvd (Nat.sub_pos_of_lt g) d
    have ax := Nat.mul_le_mul_left a (show x ≤ b-1 by omega)
    have e : (a-1)*(b-1)+(b-1) = a*(b-1) := by
      rw [← Nat.succ_mul,show (a-1).succ = a by omega]
    omega
  rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' le).mp hc)]
  omega

theorem exact_split (cop : a.Coprime b) (ha : 0 < a) (hb : 0 < b) (L k : ℕ)
    (hk : L*(a+b)+(a-1)*(b-1) ≤ k) :
    let p := split cop L k
    L ≤ p.1 ∧ L ≤ p.2 ∧ p.1 < L+b ∧ a*p.1 + b*p.2 = k := by
  let F := k - L*(a+b)
  have r := (residue_spec cop hb F).1
  obtain e := point cop ha hb F (by unfold F; omega)
  have u : L*(a+b)+F = k := by unfold F; omega
  unfold split
  dsimp only
  refine ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.add_lt_add_left r _,?_⟩
  exact Eq.trans (by ring : a*(L+residue cop F)+b*(L+(F-a*residue cop F)/b) =
    L*(a+b)+(a*residue cop F+b*((F-a*residue cop F)/b))) ((congrArg (L*(a+b)+·) e).trans u)

theorem before (cop : a.Coprime b) (x y : ℕ) :
    a*x + b*y + 1 ≠ (a-1)*(b-1) := by
  intro e
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e
  have u : a*b = a*(x+1)+b*(y+1) := by
    have z := congrArg (fun t => t + (a-1) + b) e
    dsimp only at z
    have z' : (a-1)*(b-1)+(a-1)+b = a*b := by
      rw [← Nat.mul_succ,show (b-1).succ = b by omega,← Nat.succ_mul,show (a-1).succ = a by omega]
    rw [z'] at z
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  have d : b ∣ a*(x+1) := by
    have v : b ∣ a*b - b*(y+1) := Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
    rwa [u,Nat.add_sub_cancel] at v
  have w := Nat.le_of_dvd (Nat.succ_pos x) (cop.symm.dvd_of_dvd_mul_left d)
  have l := Nat.mul_le_mul_left a w
  have g := Nat.mul_pos hb (Nat.succ_pos y)
  exact (Nat.lt_add_of_pos_right g).not_ge (u ▸ l)

theorem original (L k i j : ℕ)
    (hk : L*(2^i+3^j) + 2^i*3^j ≤ k) :
    let p := split ((by decide : Nat.Coprime 2 3).pow i j) L k
    L ≤ p.1 ∧ L ≤ p.2 ∧ p.1 < L+3^j ∧ 2^i*p.1+3^j*p.2 = k :=
  exact_split _ (by positivity) (by positivity) L k
    ((Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) _).trans hk)
end JointSplit119
#print axioms JointSplit119.residue_spec
#print axioms JointSplit119.point
#print axioms JointSplit119.exact_split
#print axioms JointSplit119.before
#print axioms JointSplit119.original

import Check119.StocJointUnion
namespace JointBlocks119
open Finset OADistance119 StocSize119 OATransferMargin119 OAUniform119
variable {B h T Q m t n : ℕ}

/-- Single-pair union bound, with both ceilings present. -/
theorem collision (hb : 0 < B) (hh : 4 ≤ h)
    (hq : 64*h*2^(up (32*h*T) B) ≤ Q) :
    let k := up B (8*h)
    B.choose k * 2^(4*T) ≤ Q^k := by
  intro k
  let r := up (32*h*T) B
  have x : B ≤ k*(8*h) := (up_bounds _ _ (by omega : 1 ≤ 8*h)).1
  have y : 32*h*T ≤ r*B := (up_bounds _ _ hb).1
  have pk : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at x; omega)
  have e : 4*T ≤ r*k := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 8*h)
    calc
      _ = 32*h*T := by ring
      _ ≤ r*B := y
      _ ≤ r*(k*(8*h)) := Nat.mul_le_mul_left _ x
      _ = _ := by ring
  have c : B.choose k ≤ (64*h)^k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pk (n:=k))
    rw [← mul_pow]
    refine (choose_power B k).trans (Nat.pow_le_pow_left ?_ _)
    nlinarith
  refine (Nat.mul_le_mul c (Nat.pow_le_pow_right (by decide : 0 < 2) e)).trans ?_
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left hq _

theorem pairs (hb : 0 < B) (hh : 4 ≤ h)
    (hq : 64*h*2^(up (32*h*T) B) ≤ Q) {N : ℕ} (hn : 2 ≤ N) (cap : N ≤ 2^T) :
    let k := up B (8*h)
    4*N^2 * B.choose k ≤ Q^k := by
  intro k
  rw [mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (collision hb hh hq)
  have a : 4 ≤ (2^T)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left (hn.trans cap) 2)
  exact (Nat.mul_le_mul a (Nat.pow_le_pow_left cap 2)).trans_eq (by rw [← pow_add,← pow_mul]; congr 1; ring)

theorem scale (hb : 0 < B) (hh : 4 ≤ h) (le : B ≤ m)
    {a : ℕ} (low : a < up B (8*h)) :
    4*h*(a*((m+B-1)/B)) ≤ m := by
  have d := Nat.div_mul_le_self (m+B-1) B
  have e : a*(8*h) ≤ B := by
    have t := (Nat.le_div_iff_mul_le (by positivity : 0 < 8*h)).mp
      (show a+1 ≤ (B+8*h-1)/(8*h) from low)
    rw [Nat.succ_mul] at t
    omega
  have w := Nat.mul_le_mul_left ((m+B-1)/B) e
  have u : 2*(4*h*(a*((m+B-1)/B))) = (m+B-1)/B*(a*(8*h)) := by ring
  omega

variable {U Z D : Type} [Fintype U] [Fintype Z] [AddCommGroup Z] [AddCommGroup D]
  [DecidableEq D]

def tag (G : Z →+ (Fin B → D)) (s : U → Fin B → D) (i : U) (z : Z) := G z + s i

omit [Fintype U] in
theorem law (G : Z →+ (Fin B → D)) (s : U → Fin B → D) (ht : t ≤ B)
    (rank : ∀ J : Finset (Fin B), J.card = t →
      Function.Surjective (project J G)) (A : Finset (Fin B)) (ha : A.card ≤ t) :
    SameLaw A (tag G s) := by
  intro i j p
  obtain ⟨J,sub,l⟩ := exists_superset_card_eq ha (by simpa using ht : t ≤ Fintype.card (Fin B))
  obtain ⟨z,u⟩ := rank J l (fun q => s i q - s j q)
  apply card_equiv (Equiv.addRight z)
  intro x
  have g : project A (tag G s j) (x+z) = project A (tag G s i) x := by
    funext k
    have y : G z k = s i k - s j k := congrFun u ⟨k.val,sub k.property⟩
    simp only [project,tag,map_add,Pi.add_apply,y]
    abel
  simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,g]

variable [NeZero n]
theorem ready (X : U → Fin m → Fin n) (G : Z →+ (Fin B → D)) (s : U → Fin B → D)
    (hh : 4 ≤ h) (hb : 0 < B) (ht : t ≤ B) (le : B ≤ m)
    (rank : ∀ J : Finset (Fin B), J.card = t → Function.Surjective (project J G))
    (hu : ∀ J : Finset (Fin m), J.card = t → UniformOn J X)
    (p : ∀ i j : U × Z, i ≠ j →
      (univ.filter fun k => tag G s i.1 i.2 k = tag G s j.1 j.2 k).card < up B (8*h)) :
    JointUnion119.Ready t h (fun i : U × Z => X i.1)
      (fun i k => tag G s i.1 i.2 (period m hb k)) := by
  constructor
  · intro i j ne
    exact (Nat.mul_le_mul_left _ (period_agree m hb _ _)).trans (scale hb hh le (p i j ne))
  · intro f J hj a
    have v := OATransferMargin119.exact_count X (tag G s) (period m hb) f t hu (law G s ht rank) J hj a
    rw [Fintype.card_fin,← Fintype.card_prod] at v
    exact v
end JointBlocks119
#print axioms JointBlocks119.collision
#print axioms JointBlocks119.pairs
#print axioms JointBlocks119.scale
#print axioms JointBlocks119.law
#print axioms JointBlocks119.ready

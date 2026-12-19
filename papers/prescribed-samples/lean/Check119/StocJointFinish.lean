import Check119.StocJointBlocks
import Check119.StocJointLarge

namespace JointUnion119
open StocInput119 StocTilt119 StocExpose119 Finset

def Gate (n m h N : ℕ) : Prop :=
  if 16*h^2 ≤ n then N^(8*h) ≤ n^m else N^(64*h^2) ≤ n^m

theorem small_gate {n m h N : ℕ} (hh : 4 ≤ h) (hn : 2 ≤ N)
    (cut : N^(64*h^2) ≤ n^m) : (2*N^2)^(16*h^2) < n^m := by
  have b : 2*N^2 ≤ N^3 :=
    (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  refine (Nat.pow_le_pow_left b _).trans_lt (lt_of_lt_of_le ?_ cut)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right hn (by nlinarith [show 0 < h^2 by positivity])

variable {m n t h : ℕ} [NeZero n] {I Q : Type} [Fintype I] [Fintype Q]
  [DecidableEq I] [DecidableEq Q]

theorem under_gate (hn : 2 ≤ n) (hh : 4 ≤ h) (hm : 0 < m)
    (hs : n ≤ Fintype.card I) (cut : Gate n m h (Fintype.card I))
    (X : I → Fin m → Fin n) (a : I → Fin m → Q) (ok : Ready t h X a) :
    (∑ i, ((univ.filter (fail h X a i)).card:ℝ)) < (Fintype.card (Fin m → Q → Fin n):ℝ) := by
  have hd : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have pos : 0 < Fintype.card I := by omega
  unfold Gate at cut
  split at cut
  next g => exact initial_large hd hh hm pos (by simpa using g) (by simpa using cut) X a ok.1
  next => exact initial hd hh pos (by simpa using small_gate hh (hn.trans hs) cut) X a ok.1

def produce (h : ℕ) (e : Fin (Fintype.card I) ≃ I) (X : I → Fin m → Fin n)
    (a : I → Fin m → Q) (ie : Index m Q ≃ Fin (Fintype.card (Index m Q))) :=
  let z := chooseShift h X a (finCongr (Fintype.card_fin n).symm) ie
  (numbered e X a z.1,z.2)

theorem result (hn : 2 ≤ n) (hh : 4 ≤ h) (hm : 0 < m)
    (hs : n ≤ Fintype.card I) (hq : Fintype.card Q ≤ Fintype.card I)
    (cut : Gate n m h (Fintype.card I))
    (e : Fin (Fintype.card I) ≃ I) (X : I → Fin m → Fin n) (a : I → Fin m → Q)
    (ie : Index m Q ≃ Fin (Fintype.card (Index m Q))) (ok : Ready t h X a) :
    let z := produce h e X a ie
    OAAny119.Spec t z.1 ∧ StocArrays119.Close h z.1 ∧ z.2 ≤ poly (m*Fintype.card I) := by
  have hd : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let de := finCongr (Fintype.card_fin n).symm
  let z := chooseShift h X a de ie
  obtain ⟨good,cost⟩ := output_size
    (fun i : I × I => X i.1) (fun i => X i.2) (fun i => a i.1) (fun i => a i.2)
    (fun i k => if i.1 = i.2 then false else reject m (Fintype.card (Fin n)) h k) de ie
    (Fintype.card I) hm (by simpa using hs) hq (by rw [Fintype.card_prod,sq])
    (under_gate hn hh hm hs cut X a ok)
  have near : ∀ i j, i ≠ j → Near h (shifted (X i) (a i) z.1) (shifted (X j) (a j) z.1) := by
    intro i j ne
    apply (near_iff hm _ _).mpr
    exact lt_of_not_ge fun g => good (i,j) ((fail_iff hd hh X a i j z.1).mpr ⟨ne,g⟩)
  obtain ⟨r,u⟩ := finish hn hh e X a ok z.1 near
  exact ⟨r,u,cost⟩

variable {J R : Type} [Fintype J] [Fintype R] [DecidableEq J] [DecidableEq R]

theorem joint {L k d f : ℕ} (hn : 2 ≤ n) (hh : 4 ≤ h) (hm : 0 < m)
    (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hk : L*(2^d+3^f)+2^d*3^f ≤ k)
    (cut : Gate n m h (k*n^t))
    (left : Fintype.card I = 2^d*(JointSplit119.split
      ((by decide : Nat.Coprime 2 3).pow d f) L k).1*n^t)
    (right : Fintype.card J = 3^f*(JointSplit119.split
      ((by decide : Nat.Coprime 2 3).pow d f) L k).2*n^t)
    (cq : Fintype.card Q ≤ 2^d) (cr : Fintype.card R ≤ 3^f)
    (e : Fin (Fintype.card (I ⊕ J)) ≃ I ⊕ J)
    (ie : Index m (Q ⊕ R) ≃ Fin (Fintype.card (Index m (Q ⊕ R))))
    (X : I → Fin m → Fin n) (a : I → Fin m → Q)
    (Y : J → Fin m → Fin n) (b : J → Fin m → R)
    (x : Ready t h X a) (y : Ready t h Y b) :
    let z := produce h e (base X Y) (label a b) ie
    Fintype.card (I ⊕ J) = k*n^t ∧ OAAny119.Spec t z.1 ∧
      StocArrays119.Close h z.1 ∧ z.2 ≤ poly (m*(k*n^t)) := by
  obtain ⟨p,q,_,eq⟩ := JointSplit119.original L k d f hk
  have size : Fintype.card (I ⊕ J) = k*n^t := by
    rw [Fintype.card_sum,left,right,← Nat.add_mul,eq]
  have a1 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have lo : n ≤ Fintype.card (I ⊕ J) := by
    rw [size]
    exact (Nat.le_self_pow (by omega : t ≠ 0) n).trans (Nat.le_mul_of_pos_left _ a1)
  have tagSize : Fintype.card (Q ⊕ R) ≤ Fintype.card (I ⊕ J) := by
    rw [Fintype.card_sum,Fintype.card_sum,left,right]
    exact Nat.add_le_add
      (cq.trans ((Nat.le_mul_of_pos_right _ (hl.trans p)).trans (Nat.le_mul_of_pos_right _ (by positivity))))
      (cr.trans ((Nat.le_mul_of_pos_right _ (hl.trans q)).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  rw [← size] at cut
  obtain ⟨s,u,c⟩ := result hn hh hm lo tagSize cut e _ _ ie (combine x y)
  exact ⟨size,s,u,c.trans_eq (congrArg (fun K => poly (m*K)) size)⟩
end JointUnion119
#print axioms JointUnion119.small_gate
#print axioms JointUnion119.under_gate
#print axioms JointUnion119.result
#print axioms JointUnion119.joint

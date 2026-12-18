import Check119.Pow50Build
noncomputable section
namespace Pow50
open Tri119 P50 Flag50 Finset
variable {I : Type} {d n : ℕ}

def row (v : I × Fin d → ℝ) (i : I) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := proj v x i
  map_add' x y := by simp only [proj,Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' r x := by
    simp only [proj,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl (fun j _ => smul_comm _ _ _)

theorem witness [Fintype I] (k : ℕ) (hd : 1 ≤ d) (hm : Fintype.card I ≤ (k+1)*(d-1))
    (v : I × Fin d → ℝ) :
    ∃ X Y : Fin (2^k) → Fin d → ℝ, Function.Injective X ∧ Function.Injective Y ∧
      (∀ i j,X i ≠ Y j) ∧ Flag50.Match v X Y := by
  obtain ⟨X,Y,x,y,h,w⟩ := construct hd (by simp) (row v) k univ
    (by simpa only [card_univ] using hm)
  exact ⟨X,Y,x,y,h,fun i => w i (mem_univ _)⟩

theorem lower (d k m : ℕ) (hd : 2 ≤ d) (hm : m ≤ (k+1)*(d-1)) (v : Fin m × Fin d → ℝ) :
    ¬ Flag50.Recover (2^k) v := by
  obtain ⟨X,Y,_,_,off,h⟩ := witness k (by omega : 1 ≤ d) (by simpa using hm) v
  intro ok
  obtain ⟨p,hp⟩ := ok X Y h
  let a : Fin (2^k) := ⟨0,by positivity⟩
  exact off a (p a) (hp a)

theorem step {v : I × Fin d → ℝ} (ok : Recover (n+1) v) : Recover n v := by
  intro X Y h
  let pad := fun (Z : Fin n → Vec d) (i : Fin (n+1)) => Fin.cases (motive:=fun _ => Vec d) 0 Z i
  have pad_eq (Z) : tail (0 : Fin (n+1)) (pad Z) = Z := by ext j;simp [tail,pad,finSuccEquiv']
  have s := ok (pad X) (pad Y) (fun i => by
    apply (cancel (X:=fun a => proj v (pad X a) i) (Y:=fun a => proj v (pad Y a) i) 0 0 (by simp [pad])).mpr
    change Same (fun a => proj v (tail 0 (pad X) a) i) (fun a => proj v (tail 0 (pad Y) a) i)
    rw [pad_eq,pad_eq];exact h i)
  have z := (cancel (X:=pad X) (Y:=pad Y) 0 0 (by simp [pad])).mp s
  rw [pad_eq,pad_eq] at z
  exact z

theorem padded (d k m n : ℕ) (hd : 2 ≤ d) (hn : 2^k ≤ n) (hm : m ≤ (k+1)*(d-1))
    (v : Fin m × Fin d → ℝ) : ¬ Recover n v := by
  induction hn with
  | refl => exact lower d k m hd hm v
  | step _ ih => exact fun h => ih (step h)

theorem universal (d n m : ℕ) (hd : 2 ≤ d) (hn : 0 < n)
    (hm : m ≤ Nat.log 2 (2*n)*(d-1)) (v : Fin m × Fin d → ℝ) : ¬ Recover n v := by
  rw [mul_comm 2 n,Nat.log_mul_base Nat.one_lt_two hn.ne'] at hm
  exact padded d (Nat.log 2 n) m n hd (Nat.pow_log_le_self 2 hn.ne') hm v
end Pow50
#print axioms Pow50.witness
#print axioms Pow50.lower
#print axioms Pow50.step
#print axioms Pow50.padded
#print axioms Pow50.universal

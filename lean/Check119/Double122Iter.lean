import Check119.Double122H1
import Mathlib.Data.Nat.Log
namespace Double122
noncomputable section
open Finset Module
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : I → E →ₗ[ℝ] ℝ)
    (J : Finset I) {n k d r : ℕ}
theorem singular (B : Finset I) (h : B.card < finrank ℝ E) :
    ∃ v : E, v ≠ 0 ∧ ∀ i ∈ B, A i v = 0 := by
  let F := LinearMap.pi (fun i : B => A i)
  have no : ¬ Function.Injective F := by
    intro hF
    have e := LinearMap.finrank_le_finrank_of_injective hF
    rw [finrank_pi,Fintype.card_coe] at e
    exact h.not_ge e
  rw [← LinearMap.ker_eq_bot] at no
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot no
  exact ⟨v,h0,fun i hi => congrFun (show F v = 0 from hv) ⟨i,hi⟩⟩

omit [NormedSpace ℝ E] in
theorem one (x y : Fin 1 → E) : D x y = ‖x 0 - y 0‖^2 := by
  obtain ⟨p,hp⟩ := opt x y
  rw [hp,cost,Fintype.sum_unique]
  rw [show p default = 0 from Subsingleton.elim _ _];rfl

def gain := Real.sqrt (sInf {b : ℝ | ∃ v : E, v ≠ 0 ∧
    b = (∑ i ∈ J, (A i v)^2) / ‖v‖^2})
theorem singleton : L A J 1 = gain A J := by
  unfold L gain
  congr 2
  ext b
  constructor
  · rintro ⟨X,Y,h,rfl⟩
    rw [one] at h
    refine ⟨X 0-Y 0,?_,?_⟩
    · intro e; simp [e] at h
    · simp [obs,one,map_sub,Real.norm_eq_abs]
  · rintro ⟨v,hv,rfl⟩
    refine ⟨fun _ => v,0,?_,?_⟩
    · rw [one];simp;positivity
    · simp [obs,one,Real.norm_eq_abs]

variable [Nontrivial E]
theorem iter (dim : finrank ℝ E = d) (hd : 0 < d) (hk : 0 < k) (l : ℕ)
    (S : Finset I) (sub : J ⊆ S) (nc : S.card = J.card + l*(d-1)) :
    L A S (2^l*k) ≤ L A J k := by
  classical
  induction l generalizing S with
  | zero =>
    have eq := eq_of_subset_of_card_le sub (by simpa using nc.le)
    simp [eq]
  | succ l ih =>
    rw [Nat.succ_mul] at nc
    obtain ⟨B,hB,b⟩ := exists_subset_card_eq
      (show d-1 ≤ (S \ J).card by rw [card_sdiff_of_subset sub];omega)
    have bs : B ⊆ S := hB.trans sdiff_subset
    have js : J ⊆ S \ B := fun i hi =>
      mem_sdiff.mpr ⟨sub hi,fun iB => (mem_sdiff.mp (hB iB)).2 hi⟩
    obtain ⟨v,hv,h⟩ := singular A B (by rw [dim,b];omega)
    rw [pow_succ',mul_assoc]
    refine le_trans (double A (S \ B) S sdiff_subset (by positivity) v hv ?_)
      (ih _ js (by rw [card_sdiff_of_subset bs,b];omega))
    intro i hi hn
    exact h i (by_contra fun iB => hn (mem_sdiff.mpr ⟨hi,iB⟩))

theorem worst (dim : finrank ℝ E = d) (hd : 0 < d) (hn : 0 < n)
    (S : Finset I) (sub : J ⊆ S)
    (m : S.card = (1 + Nat.log 2 n)*(d-1)+r) (j : J.card = d-1+r) :
    L A S n ≤ gain A J := by
  have le := Nat.pow_log_le_self 2 hn.ne'
  have it := iter A J dim hd (Nat.zero_lt_one) (Nat.log 2 n) S sub
    (by rw [j,m,add_mul,one_mul];omega)
  rw [mul_one,singleton] at it
  exact (pad A S (by positivity) le).trans it
end
end Double122
#print axioms Double122.singular
#print axioms Double122.singleton
#print axioms Double122.iter
#print axioms Double122.worst

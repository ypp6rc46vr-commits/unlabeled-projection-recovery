import Check119.Hex52Ambient
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
namespace Hex52
open P50 Module Submodule Set Algebra
noncomputable section
variable {E F : FieldQ} {A B C : Sub} {t : ℕ}

variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ} {σ : I → Perm 5}

open Finset in
structure Case (v : I × Fin d → ℝ) (X Y : Side 5 d) (σ : I → Perm 5) : Prop where
  alg : AlgebraicIndependent ℚ v
  hd : 10 ≤ d
  m : Fintype.card I = 3*d-1
  cx : ∑ i,X i=0
  cy : ∑ i,Y i=0
  off : ∀ i j,X i≠Y j
  ix : Function.Injective X
  iy : Function.Injective Y
  z : ∀ i a,∑ j,diff X Y (σ i) a j*v (i,j)=0
  edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1

namespace Case
open Finset
theorem pos (h : Case v X Y σ) (g : Perm 5) : 1 ≤ rank X Y g := by
  apply finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨diff X Y g 0,Submodule.subset_span (Set.mem_range_self _)⟩,
    fun e => h.off _ _ (sub_eq_zero.mp (congrArg Subtype.val e))⟩
theorem line_zero (c : Case v X Y σ) (i : I) (x : Vec d) (hx : x ∈ line X Y (σ i)) :
    ∑ k,x k*v (i,k)=0 := by
  unfold line at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx;exact c.z i j
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply,add_mul,sum_add_distrib,a,b,zero_add]
  | smul a x _ b => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,b,mul_zero]

end Case
theorem cut_rank {E : FieldQ} (a : Gen E A) :
    finrank E (cut E A) = finrank ℝ A :=
  (exact_dim (good E) (show cut E A ≤ R E from inf_le_left)).symm.trans (by rw [a.cut_eq])

theorem sliceE {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] 
    [AddCommGroup W] [Module k W] (A : Submodule k V) [FiniteDimensional k A] (f : V →ₗ[k] W) :
    finrank k (A.map f) + finrank k (A ⊓ LinearMap.ker f : Submodule k V) = finrank k A := by
  have a := (f.comp A.subtype).finrank_range_add_finrank_ker
  have b := (Submodule.equivMapOfInjective _ A.subtype_injective
    (LinearMap.ker (f.comp A.subtype))).finrank_eq
  rw [LinearMap.range_comp,range_subtype,b] at a
  have h : (LinearMap.ker (f.comp A.subtype)).map A.subtype = A ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩;exact ⟨u.property,h⟩
    exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  rw [h] at a
  exact a

def model (E : FieldQ) (X Y : Side 5 d) := (cut E W).map ((T X Y).restrictScalars E)
theorem size (c : Case v X Y σ) (a : Gen E (K X Y)) :
    finrank E (model E X Y) = dim X Y ∧ finrank ℝ (realify (model E X Y)) = dim X Y := by
  let f := T X Y
  letI := finiteDimensional_of_le (show cut E W ≤ R E from inf_le_left)
  have e : cut E W ⊓ LinearMap.ker (f.restrictScalars E) = cut E (K X Y) := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  have s := sliceE (cut E W) (f.restrictScalars E)
  rw [e,cut_rank a,cut_rank (W_gen E),W_dim] at s
  have k := dimK X Y c.cx
  change finrank E (model E X Y) + finrank ℝ (K X Y) = 11 at s
  have u := slice W f
  rw [W_dim,inf_comm] at u
  change finrank ℝ (W.map f) + finrank ℝ (K X Y) = 11 at u
  have span : realify (model E X Y) = W.map f := by
    have h := congrArg (Submodule.map f) (W_gen E).cut_eq
    unfold realify at h
    rw [Submodule.map_span] at h
    exact h
  rw [span]
  omega

theorem transfer (c : Case v X Y σ) (a : Gen E (K X Y)) (cost : trdeg ℚ E ≤ t) :
    (∑ i,rank X Y (σ i)) < d*dim X Y + t := by
  let S := model E X Y
  letI := finiteDimensional_of_le (show cut E W ≤ R E from inf_le_left)
  letI : FiniteDimensional E S := by unfold S model;infer_instance
  have ⟨p,q⟩ := size c a
  have pos : 0 < finrank ℝ (realify S) := lt_of_lt_of_eq (lt_of_lt_of_le (by decide : 0 < 1) (show 1 ≤ dim X Y by exact (c.pos (Equiv.refl _)).trans (by unfold rank line dim; apply Submodule.finrank_mono; apply span_le.mpr; rintro _ ⟨j,rfl⟩;exact sub_mem (subset_span (Or.inl (Set.mem_range_self j))) (subset_span (Or.inr (Set.mem_range_self _)))))) q.symm
  let U i := span E (range (P50.diff X Y (σ i)))
  have sub (i) : U i ≤ S := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    let u := (one j,one (σ i j))
    have h : u ∈ cut E W := ⟨fun _ => ⟨one_mem E _ _,one_mem E _ _⟩,
      by change mass u = 0;simp [u,Hex52.one,mass,Pi.single_apply]⟩
    refine ⟨u,h,?_⟩
    change T X Y u = _
    simp [T,u,comb,Hex52.one,Pi.single_apply,P50.diff,sub_eq_add_neg,ite_smul]
  have l (i) : realify (U i)=line X Y (σ i) := span_span_of_tower E ℝ _
  have z (i) (x) (h : x ∈ U i) : ∑ j,x j*v (i,j)=0 := by
    have w : x ∈ realify (U i) := subset_span h
    rw [l] at w
    exact Case.line_zero c i x w
  have h := budget v c.alg E cost S (p.trans q.symm).le S le_rfl pos U sub z
  rw [q] at h
  refine lt_of_eq_of_lt ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [inf_eq_right.mpr (up (sub i)),l]
  rfl
end
end Hex52

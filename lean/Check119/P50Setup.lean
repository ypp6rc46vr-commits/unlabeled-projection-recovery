import Check119.P50Cancel
import Check119.P50High
import Check119.P50Two
namespace P50
open Finset Tri119 Q122Count Module
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Side 4 d} {σ : I → Perm 4}
theorem simple (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i)
    (off : ∀ a b, X a ≠ Y b) : Function.Injective X := by
  classical
  intro a b e
  by_contra ne
  let S := fun j k => univ.filter (fun i => σ i j = k)
  have q (k) : (S a k).card + (S b k).card ≤ d-1 := by
    have dis : Disjoint (S a k) (S b k) := disjoint_left.mpr fun i x y =>
      ne ((σ i).injective ((mem_filter.mp x).2.trans (mem_filter.mp y).2.symm))
    rw [← card_union_of_disjoint dis]
    apply le_trans _ (capacity hd sp _ _ (off a k))
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with z|z
    · rw [h i a,(mem_filter.mp z).2]
    rw [e,h i b,(mem_filter.mp z).2]
  have t (j) : ∑ k, (S j k).card = 3*d-2 := by
    unfold S
    rw [← card_eq_sum_card_fiberwise (s:=univ) (f:=fun i => σ i j) (t:=univ) (fun i _ => mem_univ _),card_univ,m]
  have r := sum_le_sum (s:=univ) (fun k _ => q k)
  rw [sum_add_distrib,t,t,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at r
  omega
theorem sumEq (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark v)
    (h : ∀ i a, proj v (X a) i = proj v (Y (σ i a)) i) :
    (∑ a, X a) = ∑ b, Y b := by
  have sum (Z : Fin 5 → Fin d → ℝ) (i : I) :
      proj v (∑ a, Z a) i = ∑ a, proj v (Z a) i := by
    simp only [proj,sum_apply,smul_sum]
    rw [sum_comm]
  apply separate sp univ (by rw [card_univ,m];omega)
  intro i _
  rw [sum,sum]
  exact Fintype.sum_equiv (σ i) _ _ (h i)

structure Case (v : I × Fin d → ℝ) (X Y : Side 4 d) (σ : I → Perm 4) : Prop where
  alg : AlgebraicIndependent ℚ v
  hd : 6 ≤ d
  m : Fintype.card I = 3*d-2
  cx : ∑ i,X i=0
  cy : ∑ i,Y i=0
  off : ∀ i j,X i≠Y j
  ix : Function.Injective X
  iy : Function.Injective Y
  z : ∀ i a,∑ j,diff X Y (σ i) a j*v (i,j)=0
  edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1

theorem setup (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : 6 ≤ d) (bad : ¬works v) :
    ∃ X Y σ, Case v X Y σ := by
  unfold works at bad
  push Not at bad
  obtain ⟨X,Y,h,b⟩ := bad
  have t : 2 ≤ d := by omega
  have off := disjoint t v alg X Y h b
  unfold Same at h
  choose σ eq using h
  dsimp only at eq
  have m := Fintype.card_fin (3*d-2)
  have sp := spark_of_independent v alg
  have e := sumEq t m sp eq
  have ix := simple t m sp eq off
  have iy := simple (X:=Y) (Y:=X) (σ:=fun i => (σ i).symm) t m sp
    (fun i a => by simpa using (eq i ((σ i).symm a)).symm) (fun a b => (off b a).symm)
  let c := (5:ℝ)⁻¹ • ∑ i,X i
  have cx : ∑ i,(X i-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,sub_eq_zero]
    unfold c;rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul];norm_num
  have cy : ∑ i,(Y i-c)=0 := by
    rw [sum_sub_distrib,←e,←sum_sub_distrib];exact cx
  refine ⟨fun i => X i-c,fun i => Y i-c,σ,alg,hd,m,cx,cy,
    fun i j q => off i j (sub_left_inj.mp q),fun _ _ q => ix (sub_left_inj.mp q),
    fun _ _ q => iy (sub_left_inj.mp q),?_,?_⟩
  · intro i a
    change ((X a-c)-(Y (σ i a)-c)) ⬝ᵥ (fun k => v (i,k))=0
    rw [sub_sub_sub_cancel_right,dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (eq i a)
  intro a b
  apply le_trans _ (capacity t sp _ _ (off a b))
  exact card_le_card (fun i x => mem_filter.mpr ⟨mem_univ _,by rw [eq i a,(mem_filter.mp x).2]⟩)

namespace Case
theorem middle (h : Case v X Y σ) : 3 ≤ dim X Y ∧ dim X Y ≤ 5 := by
  refine ⟨?_, high v h.alg h.hd h.m X Y h.cx h.cy h.off σ h.z h.edge⟩
  by_contra! lo
  have := exclude_two v h.alg X Y h.off σ h.z (by omega)
  have := h.hd
  have := h.m
  omega

theorem cap (h : Case v X Y σ) (g : Perm 4) :
    (∑ i,rank X Y (σ i)) < d * dim X Y + price 4 4 (dim X Y) (rank X Y g) :=
  seven v h.alg X Y h.cx h.cy h.off σ h.z g

theorem pos (h : Case v X Y σ) (g : Perm 4) : 1 ≤ rank X Y g := by
  apply finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨diff X Y g 0,Submodule.subset_span (Set.mem_range_self _)⟩,
    fun e => h.off _ _ (sub_eq_zero.mp (congrArg Subtype.val e))⟩
end Case
end P50

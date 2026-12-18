import Check119.F51Five
namespace Low51
open P50 Finset Tri119 Q122Count Module
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Side 4 d} {σ : I → Perm 4}
structure Config (v : I × Fin d → ℝ) (X Y : Side 4 d) (σ : I → Perm 4) : Prop where
  alg : AlgebraicIndependent ℚ v
  hd : 4 ≤ d
  small : d ≤ 5
  m : Fintype.card I = 3*d-2
  cx : ∑ i,X i=0
  cy : ∑ i,Y i=0
  off : ∀ i j,X i≠Y j
  ix : Function.Injective X
  iy : Function.Injective Y
  z : ∀ i a,∑ j,diff X Y (σ i) a j*v (i,j)=0
  edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1

theorem setup (v : Fin (3*d-2) × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v)
    (hd : 4 ≤ d) (small : d ≤ 5) (bad : ¬works v) :
    ∃ X Y σ, Config v X Y σ := by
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
  refine ⟨fun i => X i-c,fun i => Y i-c,σ,alg,hd,small,m,cx,cy,
    fun i j q => off i j (sub_left_inj.mp q),fun _ _ q => ix (sub_left_inj.mp q),
    fun _ _ q => iy (sub_left_inj.mp q),?_,?_⟩
  · intro i a
    change ((X a-c)-(Y (σ i a)-c)) ⬝ᵥ (fun k => v (i,k))=0
    rw [sub_sub_sub_cancel_right,dotProduct_comm,dotProduct_sub]
    exact sub_eq_zero.mpr (eq i a)
  intro a b
  apply le_trans _ (capacity t sp _ _ (off a b))
  exact card_le_card (fun i x => mem_filter.mpr ⟨mem_univ _,by rw [eq i a,(mem_filter.mp x).2]⟩)

namespace Config
theorem middle (h : Config v X Y σ) : 3 ≤ dim X Y ∧ dim X Y ≤ 5 := by
  refine ⟨?_, (Submodule.finrank_le (hull X Y)).trans (by simpa [Vec] using h.small)⟩
  by_contra! lo
  have := exclude_two v h.alg X Y h.off σ h.z (by omega)
  have := h.hd
  have := h.m
  omega

theorem cap (h : Config v X Y σ) (g : Perm 4) :
    (∑ i,rank X Y (σ i)) < d * dim X Y + price 4 4 (dim X Y) (rank X Y g) :=
  seven v h.alg X Y h.cx h.cy h.off σ h.z g

theorem pos (h : Config v X Y σ) (g : Perm 4) : 1 ≤ rank X Y g := by
  apply finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨diff X Y g 0,Submodule.subset_span (Set.mem_range_self _)⟩,
    fun e => h.off _ _ (sub_eq_zero.mp (congrArg Subtype.val e))⟩
end Config
end Low51

namespace Low51
open P50 P50Perm Module Submodule Finset
open scoped Classical
variable {d : ℕ} {X Y : Side 4 d} {g h t : P50.Perm 4}
variable {I : Type} [Fintype I] {v : I × Fin d → ℝ} {σ : I → P50.Perm 4}

theorem line_zero (c : Config v X Y σ) (i : I) (x : Vec d) (hx : x ∈ line X Y (σ i)) :
    ∑ k,x k*v (i,k)=0 := by
  unfold line at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx;exact c.z i j
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply,add_mul,sum_add_distrib,a,b,zero_add]
  | smul a x _ b => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,b,mul_zero]

theorem axis_cap (c : Config v X Y σ) (g : P50.Perm 4) (A : Finset I)
    (inside : ∀ i ∈ A, line X Y g ≤ line X Y (σ i)) : A.card ≤ d-1 := by
  let x := P50.diff X Y g 0
  have ne : x ≠ 0 := sub_ne_zero.mpr (c.off _ _)
  have cap := Q122Count.capacity (by have := c.hd;omega)
    (Q122Count.spark_of_independent v c.alg) x 0 ne
  apply le_trans _ cap
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have eq := line_zero c i x (inside i hi (subset_span (Set.mem_range_self _)))
  simpa only [Tri119.proj,Pi.zero_apply,smul_zero,sum_const_zero,smul_eq_mul,
    zero_mul,mul_comm (v (i,_))] using eq

theorem rows_four (c : Config v X Y σ) (lo : 4 ≤ dim X Y) :
    (univ.filter fun i => P50.rank X Y (σ i)=1).card ≤ d-1 := by
  let A := univ.filter fun i => P50.rank X Y (σ i)=1
  rcases A.eq_empty_or_nonempty with z|⟨i,hi⟩
  · change A.card ≤ _
    simp [z]
  exact axis_cap c (σ i) A fun j hj =>
    (axes_four c.cx c.off lo (mem_filter.mp hi).2 (mem_filter.mp hj).2).le

theorem rows_three (c : Config v X Y σ) :
    (univ.filter fun i => P50.rank X Y (σ i)=1).card ≤ 2*(d-1) := by
  classical
  let A := univ.filter fun i => P50.rank X Y (σ i)=1
  change A.card ≤ _
  have rk (i) (hi : i ∈ A) : P50.rank X Y (σ i)=1 := (mem_filter.mp hi).2
  rcases A.eq_empty_or_nonempty with z|⟨i,hi⟩
  · simp [z]
  let P (j) := line X Y (σ i) = line X Y (σ j)
  have a := axis_cap c (σ i) (A.filter P) fun j hj => (mem_filter.mp hj).2.le
  have b : (A.filter fun j => ¬P j).card ≤ d-1 := by
    rcases (A.filter fun j => ¬P j).eq_empty_or_nonempty with z|⟨j,hj⟩
    · simp [z]
    obtain ⟨aj,nj⟩ := mem_filter.mp hj
    apply axis_cap c (σ j)
    intro k hk
    obtain ⟨ak,nk⟩ := mem_filter.mp hk
    exact (((axes_three c.cx c.off c.middle.1 (rk _ hi) (rk _ aj) (rk _ ak)).resolve_left nj).resolve_left nk).le
  rw [←filter_card_add_filter_neg_card_eq_card (s:=A) P]
  omega

theorem rows_five (c : Config v X Y σ) (lo : 5 ≤ dim X Y) (a : P50.rank X Y g=1) :
    (univ.filter fun i => P50.rank X Y (σ i) ≤ 2).card ≤ d-1 := by
  apply axis_cap c g
  intro i hi
  by_contra out
  exact (Nat.not_lt_of_ge (mem_filter.mp hi).2) (away_five c.cx c.off lo a out)

end Low51

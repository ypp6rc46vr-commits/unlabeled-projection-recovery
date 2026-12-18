import Check119.Low51Start
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000
namespace Low51
open P50 P50Perm F51 Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
open Set Algebra in
theorem low_size {E : FieldQ} (c : Config v X Y σ) (a : Gen E (K X Y)) :
    finrank E (model E X Y) = dim X Y ∧ finrank ℝ (realify (model E X Y)) = dim X Y := by
  let f := T X Y
  letI := finiteDimensional_of_le (show cut E W ≤ R E from inf_le_left)
  have e : cut E W ⊓ LinearMap.ker (f.restrictScalars E) = cut E (K X Y) := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  have s := sliceE (cut E W) (f.restrictScalars E)
  rw [e,cut_rank a,cut_rank (W_gen E),W_dim] at s
  have k := dimK X Y c.cx
  change finrank E (model E X Y) + finrank ℝ (K X Y) = 9 at s
  have u := slice W f
  rw [W_dim,inf_comm] at u
  change finrank ℝ (W.map f) + finrank ℝ (K X Y) = 9 at u
  have span : realify (model E X Y) = W.map f := by
    have h := congrArg (Submodule.map f) (W_gen E).cut_eq
    unfold realify at h
    rw [Submodule.map_span] at h
    exact h
  rw [span]
  omega

open Set Algebra in
theorem transfer {E : FieldQ} {t : ℕ} (c : Config v X Y σ) (a : Gen E (K X Y)) (cost : trdeg ℚ E ≤ t) :
    (∑ i,rank X Y (σ i)) < d*dim X Y + t := by
  let S := model E X Y
  letI := finiteDimensional_of_le (show cut E W ≤ R E from inf_le_left)
  letI : FiniteDimensional E S := by unfold S model;infer_instance
  have ⟨p,q⟩ := low_size c a
  have pos : 0 < finrank ℝ (realify S) := lt_of_lt_of_eq (lt_of_lt_of_le (by decide : 0 < 3) c.middle.1) q.symm
  let U i := span E (range (P50.diff X Y (σ i)))
  have sub (i) : U i ≤ S := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    let u := (one j,one (σ i j))
    have h : u ∈ cut E W := ⟨fun _ => ⟨one_mem E _ _,one_mem E _ _⟩,
      by change mass u = 0;simp [u,F51.one,mass,Pi.single_apply]⟩
    refine ⟨u,h,?_⟩
    change T X Y u = _
    simp [T,u,comb,F51.one,Pi.single_apply,P50.diff,sub_eq_add_neg,ite_smul]
  have l (i) : realify (U i)=line X Y (σ i) := span_span_of_tower E ℝ _
  have z (i) (x) (h : x ∈ U i) : ∑ j,x j*v (i,j)=0 := by
    have w : x ∈ realify (U i) := subset_span h
    rw [l] at w
    exact line_zero c i x w
  have h := budget v c.alg E cost S (p.trans q.symm).le S le_rfl pos U sub z
  rw [q] at h
  refine lt_of_eq_of_lt ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [inf_eq_right.mpr (up (sub i)),l]
  rfl
set_option maxHeartbeats 3000000 in
theorem two_bound (c : Config v X Y σ) (g h : Perm 4) :
    let A := dual X Y g
    let B := dual X Y h
    let j := count (A ⊓ B)
    let e := count (L g ⊓ L h)
    1 ≤ j ∧ j ≤ e ∧ j ≤ count A ∧ j ≤ count B ∧ count A+count B+dim X Y ≤ 9+j ∧
      (∑ i,rank X Y (σ i)) < d*dim X Y + fee (dim X Y) (count A) (count B) e j := by
  intro A B j e
  have ab : base ≤ A ⊓ B := le_inf (le_inf (base_K c.cx c.cy) (base_L _))
    (le_inf (base_K c.cx c.cy) (base_L _))
  have a : A ≤ K X Y := inf_le_left
  have b : B ≤ K X Y := inf_le_left
  have g' : A ≤ L g := inf_le_right
  have h' : B ≤ L h := inf_le_right
  have rk : count (K X Y) + dim X Y = 9 := by rw [add_comm];exact dimK X Y c.cx
  obtain ⟨F,u,q⟩ := two A B (A ⊓ B) (K X Y) ab a b inf_le_right g h g' h' rfl (dim X Y) rk
  refine ⟨base_dim.ge.trans (mono ab),mono (inf_le_inf g' h'),
    mono inf_le_left,mono inf_le_right,?_,transfer (t:=fee (dim X Y) (count A) (count B) e j) c u q⟩
  have le : count (A ⊔ B) ≤ count (K X Y) := mono (sup_le a b)
  have z : count (A ⊔ B)+j=count A+count B := A.finrank_sup_add_finrank_inf_eq B
  omega
theorem axis_pair (c : Config v X Y σ) {g h : Perm 4} (a : rank X Y g=1)
    (no : ¬line X Y g ≤ line X Y h)
    (types : (dim X Y=3 ∧ rank X Y h=1) ∨ (dim X Y=4 ∧ rank X Y h=2)) :
    count (dual X Y g ⊓ dual X Y h) = 2 ∧ count (L g ⊓ L h) = 2 ∧
      (∑ i,rank X Y (σ i)) < d*dim X Y + 4 := by
  have dis (i) : g i≠h i := fun e => no (common_le c.off a e)
  have cap : count (L g ⊓ L h) ≤ 2 := (disjoint_five _ _ dis).1
  obtain ⟨_,le,_,_,t,b⟩ := two_bound c g h
  have ga := count_dual X Y g
  have hb := count_dual X Y h
  have u : count (dual X Y g ⊓ dual X Y h) = 2 := by omega
  have w : count (L g ⊓ L h) = 2 := by omega
  refine ⟨u,w,?_⟩
  rw [u,w,show count (dual X Y g) = 4 by omega] at b
  rcases types with ⟨r,p⟩|⟨r,p⟩
  · rw [show count (dual X Y h)=4 by omega,r] at b
    rw [r];exact b
  rw [show count (dual X Y h)=3 by omega,r] at b
  rw [r];exact b

theorem two_pair (c : Config v X Y σ) {g h : Perm 4} (r : dim X Y=4)
    (a : rank X Y g=2) (b : rank X Y h=2) (ne : g≠h) :
    (∑ i,rank X Y (σ i)) < d*4 + 10 ∧
    (count (L g ⊓ L h) ≤ 2 → (∑ i,rank X Y (σ i)) < d*4 + 8) := by
  obtain ⟨pos,le,small,_,_,q⟩ := two_bound c g h
  have ga := count_dual X Y g
  have hb := count_dual X Y h
  have de := distinct ne
  have price (e j : ℕ) (ej : j≤e) (e4 : e≤4) (low : 1≤j) (hi : j≤3) :
      fee 4 3 3 e j ≤ 10 ∧ (e≤2 → fee 4 3 3 e j≤8) := by
    interval_cases j <;> unfold fee cost <;> omega
  rw [r,show count (dual X Y g)=3 by omega,show count (dual X Y h)=3 by omega] at q
  obtain ⟨p,w⟩ := price _ _ le de pos (by omega)
  exact ⟨q.trans_le (Nat.add_le_add_left p _),fun k => q.trans_le (Nat.add_le_add_left (w k) _)⟩

theorem five_pair (c : Config v X Y σ) {g h : Perm 4} (r : dim X Y=5)
    (a : rank X Y g=2) (b : rank X Y h=2) (ne : dual X Y g ≠ dual X Y h) :
    count (dual X Y g ⊓ dual X Y h) = 2 ∧ (∑ i,rank X Y (σ i)) < d*5 + 6 := by
  obtain ⟨_,_,_,_,t,q⟩ := two_bound c g h
  have ga : count (dual X Y g)=3 := by have := count_dual X Y g;omega
  have hb : count (dual X Y h)=3 := by have := count_dual X Y h;omega
  have z : count (dual X Y g ⊓ dual X Y h) ≠ 3 := by
    intro e
    exact ne ((eq_of_le_of_finrank_eq inf_le_left (e.trans ga.symm)).symm.trans
      (eq_of_le_of_finrank_eq inf_le_right (e.trans hb.symm)))
  have eq : count (dual X Y g ⊓ dual X Y h) = 2 := by omega
  have de := distinct (show g≠h by rintro rfl;contradiction)
  rw [r,ga,hb,eq] at q
  unfold fee cost at q
  exact ⟨eq,by omega⟩
open Finset
theorem thin (c : Config v X Y σ) (S : Finset I) (J : Sub) (k : 2 ≤ count J)
    (h : ∀ i ∈ S,J ≤ L (σ i)) : S.card ≤ 2*(d-1) := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨x,hx,no⟩ : ∃ x ∈ J,x ∉ base := by
    by_contra! a
    have z : count J ≤ 1 := (mono (show J ≤ base from fun x => a x)).trans_eq base_dim
    omega
  have eq (j) (hj : j ∈ S) := (graph (σ j) x).mp (h j hj hx)
  obtain ⟨a,b,ne⟩ : ∃ a b,x.1 a≠x.1 b := by
    by_contra! z
    apply no
    apply mem_span_singleton.mpr
    refine ⟨x.1 0,Prod.ext (funext fun l => ?_) (funext fun l => ?_)⟩
    · simpa [F51.diag] using z 0 l
    obtain ⟨j,rfl⟩ := (σ i).surjective l
    simpa [F51.diag] using (z 0 j).trans (eq i hi j)
  let T := fun a => univ.filter (fun j => x.1 a=x.2 j)
  have bound (r) : S.card ≤ (T r).card*(d-1) := by
    apply Q122Count.bins (g:=fun j => σ j r) (fun j hj => mem_filter.mpr ⟨mem_univ _,eq j hj r⟩)
    intro l _
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (c.edge _ _)
  have dis : Disjoint (T a) (T b) :=
    disjoint_left.mpr (fun _ u w => ne ((mem_filter.mp u).2.trans (mem_filter.mp w).2.symm))
  have size := card_le_univ (T a ∪ T b)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at size
  rcases (show (T a).card ≤ 2 ∨ (T b).card ≤ 2 by omega) with w|w
  · exact (bound _).trans (Nat.mul_le_mul_right _ w)
  exact (bound _).trans (Nat.mul_le_mul_right _ w)

theorem base_dual (c : Config v X Y σ) (g : Perm 4) : base ≤ dual X Y g :=
  le_inf (base_K c.cx c.cy) (base_L g)
theorem axis_gen (c : Config v X Y σ) (r : dim X Y=4)
    {g : Perm 4} (a : rank X Y g=1) (E : FieldQ) (i : I)
    (h : rank X Y (σ i)=2 ∧ ¬line X Y g ≤ line X Y (σ i)) :
    Gen E (dual X Y g ⊓ dual X Y (σ i)) ∧ count (dual X Y g ⊓ dual X Y (σ i))=2 := by
  obtain ⟨j,e,_⟩ := axis_pair c a h.2 (.inr ⟨r,h.1⟩)
  have sub : dual X Y g ⊓ dual X Y (σ i) ≤ L g ⊓ L (σ i) :=
    inf_le_inf (show dual X Y g ≤ L g from inf_le_right) (show dual X Y (σ i) ≤ L (σ i) from inf_le_right)
  exact ⟨(eq_of_le_of_finrank_eq sub (j.trans e.symm)).symm ▸ (L_gen E g).inf (L_gen E _),j⟩

end Low51

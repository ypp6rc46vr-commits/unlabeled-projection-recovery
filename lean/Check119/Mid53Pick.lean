import Check119.Mid53Pair
set_option maxHeartbeats 1800000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

variable {S : Finset I}

theorem Case.collect (c : Case v X Y σ) (k : count (K X Y)=7)
    (a : Gen E (K X Y)) (cost : trdeg ℚ E ≤ ((8:ℕ):Cardinal))
    (h : Gen E A) (ka : K X Y ≤ A) (aw : A ≤ W) (pos : 7<count A) (S : Finset I) :
    (∑ i ∈ S,(count (A ⊓ G X Y (σ i))-7)) < d*(count A-7)+8 :=
  lt_of_le_of_lt (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (c.charge k a cost h ka aw pos)

theorem different {R V Z : Type} (u : R → Prop) (f : R → V) (g : R → Z)
    (one : ∃ i j,u i ∧ u j ∧ f i≠f j) (two : ∃ i j,u i ∧ u j ∧ g i≠g j) :
    ∃ i j,u i ∧ u j ∧ f i≠f j ∧ g i≠g j := by
  by_contra! no
  obtain ⟨x,y,p,q,v⟩ := one
  have e := no x y p q v
  have same (i) (hi : u i) : g i=g x := by
    by_cases h : f i=f x
    · exact (no i y hi q (h.trans_ne v)).trans e.symm
    exact no i x hi p h
  obtain ⟨a,b,r,s,t⟩ := two
  exact t ((same a r).trans (same b s).symm)

theorem Case.pick (c : Case v X Y σ) (k : count (K X Y)=7)
    (a : Gen E (K X Y)) (cost : trdeg ℚ E ≤ ((8:ℕ):Cardinal))
    (h : Gen E H) (kh : K X Y ≤ H) (hw : H ≤ W) (sz : count H=11)
    (big : 3*d ≤ S.card+7)
    (szg : ∀ i ∈ S,count (G X Y (σ i))=9)
    (lim : ∀ i ∈ S,count (H ⊔ G X Y (σ i)) ≤ 12) :
    ∃ i j,i ∈ S ∧ j ∈ S ∧ count (H ⊔ G X Y (σ i))=12 ∧ count (H ⊔ G X Y (σ j))=12 ∧
      H ⊔ G X Y (σ i) ≠ H ⊔ G X Y (σ j) ∧ H ⊓ G X Y (σ i) ≠ H ⊓ G X Y (σ j) := by
  let U i := G X Y (σ i)
  let cross := fun i => i ∈ S ∧ count (H ⊔ U i)=12
  have hd := c.hd
  have inside (i) (hi : i ∈ S) (n : ¬cross i) : U i ≤ H := by
    have l := lim i hi
    have p : H=H ⊔ U i := eq_of_le_of_finrank_le le_sup_left
      (show count (H ⊔ U i) ≤ count H by
        have : count (H ⊔ U i)≠12 := fun e => n ⟨hi,e⟩
        change count (H ⊔ U i)≤12 at l;omega)
    exact le_sup_right.trans p.ge
  have avoid (B : Sub) (hb : H ≤ B) (bg : Gen E B) (bw : B ≤ W) (z : count B ≤ 12) :
      ∃ i,cross i ∧ H ⊔ U i ≠ B := by
    by_contra! no
    have p := mono hb
    have cap := c.collect k a cost bg (kh.trans hb) bw (by omega) S
    have y : (∑ _i ∈ S,2) < d*(count B-7)+8 := by
      refine lt_of_le_of_lt (sum_le_sum ?_) cap
      intro i hi
      have x : U i ≤ B := by
        by_cases e : cross i
        · exact le_sup_right.trans (no i e).le
        exact (inside i hi e).trans hb
      rw [inf_eq_right.mpr x,szg i hi]
    have u := Nat.mul_le_mul_left d (show count B-7 ≤ 5 by omega)
    rw [sum_const,smul_eq_mul] at y
    omega
  obtain ⟨i,ci,_⟩ := avoid H le_rfl h hw (by omega)
  have ui := ggen a (σ i)
  obtain ⟨j,cj,dj⟩ := avoid (H ⊔ U i) le_sup_left (h.sup ui) (sup_le hw (gw _ _ _)) ci.2.le
  obtain ⟨l,cl,dl⟩ : ∃ l,cross l ∧ H ⊓ U l≠H ⊓ U i := by
    by_contra! no
    have z : count (H ⊓ U i)=8 := by
      have m := midSum H (U i)
      have r : count (U i)=9 := szg i ci.1
      have := ci.2;omega
    have y := c.collect k a cost h kh hw (by omega) S
    have w := c.collect k a cost (h.inf ui) (le_inf kh (kg _ _ _)) (inf_le_left.trans hw)
      (show 7<count (H ⊓ U i) by omega) S
    have q : (∑ _l ∈ S,2) ≤ (∑ l ∈ S,(count (H ⊓ U l)-7)) +
        (∑ l ∈ S,(count (H ⊓ U i ⊓ U l)-7)) := by
      rw [←sum_add_distrib]
      refine sum_le_sum ?_
      intro l hl
      by_cases e : cross l
      · rw [←no l e,inf_assoc,inf_idem]
        have := no l e
        have : count (H ⊓ U l)=8 := by rw [this,z]
        omega
      rw [inf_eq_right.mpr (inside l hl e)]
      have : count (U l)=9 := szg l hl
      omega
    rw [sum_const,smul_eq_mul] at q
    change (∑ l ∈ S,(count (H ⊓ U i ⊓ U l)-7)) < d*(count (H ⊓ U i)-7)+8 at w
    change (∑ l ∈ S,(count (H ⊓ U l)-7)) < d*(count H-7)+8 at y
    rw [sz] at y;rw [z] at w;omega
  obtain ⟨x,y,p,q,e,t⟩ := different cross (fun i => H ⊔ U i) (fun i => H ⊓ U i)
    ⟨j,i,cj,ci,dj⟩ ⟨l,i,cl,ci,dl⟩
  exact ⟨x,y,p.1,q.1,p.2,q.2,e,t⟩
end
end Seven53

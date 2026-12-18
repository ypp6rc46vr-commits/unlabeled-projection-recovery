import Check119.Mid53Projection
import Check119.Mid53Pick
import Check119.Mid53Cover
set_option maxHeartbeats 2600000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem Case.midCover (c : Case v X Y σ) (r : dim X Y=6)
    (gh : H=L g ⊔ L h) (sup : H=G X Y g ⊔ G X Y h) (hw : count H=11)
    (ag : rank X Y g=2) (ah : rank X Y h=2)
    (aj : rank X Y j=2) (al : rank X Y l=2)
    (u : count (H ⊔ G X Y j)=12) (w : count (H ⊔ G X Y l)=12)
    (dif : H ⊔ G X Y j≠H ⊔ G X Y l) (dif' : H ⊓ G X Y j≠H ⊓ G X Y l) :
    let P := H ⊓ (G X Y j ⊔ G X Y l)
    count P=9 ∧ ∀ t,rank X Y t=2 → 8 ≤ count (P ⊓ G X Y t) := by
  intro P
  have k := midSize c.cx r
  have dj := gdim k aj
  have dl := gdim k al
  have kk := mono (le_inf (kg X Y j) (kg X Y l))
  have z := midSum (G X Y j) (G X Y l)
  obtain ⟨big,nine,eleven⟩ := axisPair hw dj dl u w dif dif' (by omega)
  refine ⟨nine,?_⟩
  intro t atwo
  have dt := gdim k atwo
  have lim := c.forbid r ag ah atwo
  rw [←sup] at lim
  by_cases sub : G X Y t ≤ H
  · have q := c.forbid r aj al atwo
    have b := midSum (G X Y j ⊔ G X Y l) (G X Y t)
    refine le_trans (b:=count ((G X Y j ⊔ G X Y l) ⊓ G X Y t)) (by omega) (mono ?_)
    exact le_inf (le_inf (inf_le_right.trans sub) inf_le_left) inf_le_right
  have st := midStrict (show H ≤ H ⊔ G X Y t from le_sup_left) (fun e => sub (le_sup_right.trans e.ge))
  have v' : count (H ⊔ G X Y t)=12 := by omega
  have b := midSum H (G X Y t)
  have x {a b : Perm 6} := project (j:=a) (l:=b) c r gh sup hw ag ah
  have y {a b : Perm 6} := project (j:=a) (l:=b) c r (gh.trans (sup_comm _ _)) (sup.trans (sup_comm _ _)) hw ah ag
  have q := Fgrid (gdim k ag) (gdim k ah) sup hw big (y aj al u w) (x aj al u w)
    (y aj atwo u v') (y al atwo w v') (x aj atwo u v') (x al atwo w v')
  exact le_trans (b:=count (H ⊓ G X Y t)) (by omega) (mono (le_inf q inf_le_right))

theorem Case.six (c : Case v X Y σ) (r : dim X Y=6)
    (pos : ∀ i,2 ≤ rank X Y (σ i)) (ex : ∃ i,rank X Y (σ i)=2) : False := by
  obtain ⟨g,h,ag,ah,e⟩ := c.fourSteps r pos ex
  obtain ⟨E,a,t⟩ := c.fieldEight r ag ah e
  have k := midSize c.cx r
  obtain ⟨sz,sup⟩ := frameEleven k ag ah e
  let H := L g ⊔ L h
  have kh : K X Y ≤ H := (kg _ _ g).trans (le_sup_left.trans sup.ge)
  have hw : H ≤ W := sup_le (L_le _) (L_le _)
  have gen : Gen E H := (L_gen _ _).sup (L_gen _ _)
  let S := univ.filter fun i => rank X Y (σ i)=2
  have two (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have l : 3*Fintype.card I ≤ (∑ i,rank X Y (σ i))+S.card := Q122.cost_lb _ 2 pos
  have m := c.m
  have hd := c.hd
  have p := transfer (t:=8) c a t
  rw [r] at p
  have big : 3*d ≤ S.card+7 := by omega
  obtain ⟨i,j,hi,hj,u,w,dif,dif'⟩ := c.pick k a t gen kh hw sz big
    (fun i hi => gdim k (two i hi)) (fun i hi => by unfold H;rw [sup];exact c.forbid r ag ah (two i hi))
  let P := H ⊓ (G X Y (σ i) ⊔ G X Y (σ j))
  obtain ⟨nine,all⟩ := c.midCover r rfl sup sz ag ah (two i hi) (two j hj) u w dif dif'
  have gp : Gen E P := gen.inf ((ggen a _).sup (ggen a _))
  have kp : K X Y ≤ P := le_inf kh ((kg X Y (σ i)).trans le_sup_left)
  have pw : P ≤ W := inf_le_left.trans hw
  have cap := c.collect k a t gp kp pw (show 7<count P by rw [nine];decide) S
  have bound : (∑ _i ∈ S,1) < d*(count P-7)+8 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) cap
    intro l hl
    exact Nat.le_sub_of_add_le (show 1+7 ≤ count (P ⊓ G X Y (σ l)) from all _ (two l hl))
  rw [sum_const,smul_eq_mul,nine] at bound
  omega
end
end Seven53

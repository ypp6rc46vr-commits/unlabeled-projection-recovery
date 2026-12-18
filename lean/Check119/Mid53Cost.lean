import Check119.Seven53Base
import Check119.Direct52Main
import Check119.Pack53Main
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 140000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

def G (X Y : Side 6 d) (g : Perm 6) : Sub := K X Y ⊔ L g

theorem midSum (A B : Sub) : count (A ⊔ B) + count (A ⊓ B)=count A+count B :=
  A.finrank_sup_add_finrank_inf_eq B
theorem midStrict (x : A ≤ B) (n : A≠B) : count A<count B :=
  finrank_lt_finrank_of_lt (lt_of_le_of_ne x n)
theorem kg (X Y : Side 6 d) (g) : K X Y ≤ G X Y g := le_sup_left
theorem lg (X Y : Side 6 d) (g) : L g ≤ G X Y g := le_sup_right
theorem gw (X Y : Side 6 d) (g) : G X Y g ≤ W := sup_le inf_le_right (L_le _)
theorem ggen (k : Gen E (K X Y)) (g) : Gen E (G X Y g) := k.sup (L_gen _ _)
theorem midSize (cx : ∑ i,X i=0) (r : dim X Y=6) : count (K X Y)=7 := by
  have : dim X Y + count (K X Y)=13 := dimK X Y cx
  omega
theorem gdim (k : count (K X Y)=7) (a : rank X Y g=2) : count (G X Y g)=9 := by
  have t := midSum (K X Y) (L g)
  have b : count (L g)=7 := dimL _
  have e : rank X Y g + count (K X Y ⊓ L g)=7 := count_dual _ _ _
  unfold G;omega

theorem gmap (X Y : Side 6 d) (g) : (G X Y g).map (T X Y)=line X Y g := by
  have z : (K X Y).map (T X Y)=⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.mem_bot ℝ).mpr (LinearMap.mem_ker.mp hx.1)
  rw [G,Submodule.map_sup,z,bot_sup_eq,imageL]

theorem costMap (k : count (K X Y)=7) (a : K X Y ≤ A) (b : A ≤ W) :
    finrank ℝ (A.map (T X Y)) + 7=count A := by
  have t := slice A (T X Y)
  have u : A ⊓ LinearMap.ker (T X Y)=K X Y :=
    le_antisymm (le_inf inf_le_right (inf_le_left.trans b)) (le_inf a inf_le_left)
  rw [u] at t
  rw [←k]
  exact t

theorem Case.charge (c : Case v X Y σ) (k : count (K X Y)=7)
    (a : Gen E (K X Y)) (cost : trdeg ℚ E ≤ ((8:ℕ):Cardinal))
    (h : Gen E A) (ka : K X Y ≤ A) (aw : A ≤ W) (pos : 7<count A) :
    (∑ i,(count (A ⊓ G X Y (σ i))-7)) < d*(count A-7)+8 := by
  let S := model E X Y
  letI := finiteDimensional_of_le (show cut E W ≤ R E from inf_le_left)
  letI : FiniteDimensional E S := by unfold S model;infer_instance
  have ⟨p,q⟩ := size c a
  let M (B : Sub) := (cut E B).map ((T X Y).restrictScalars E)
  have le (B : Sub) (w : B ≤ W) : M B ≤ S :=
    Submodule.map_mono (inf_le_inf_left _ (show B.restrictScalars E ≤ W.restrictScalars E from w))
  have eq (B : Sub) (b : Gen E B) : realify (M B)=B.map (T X Y) := by
    have u := congrArg (Submodule.map (T X Y)) b.cut_eq
    unfold realify at u
    rw [Submodule.map_span] at u
    exact u
  have ph : 0<finrank ℝ (realify (M A)) := by rw [eq A h];have := costMap k ka aw;omega
  have z (i) (x) (hx : x ∈ M (G X Y (σ i))) : ∑ j,x j*v (i,j)=0 := by
    have w : x ∈ realify (M (G X Y (σ i))) := subset_span hx
    rw [eq _ (ggen a _),gmap] at w
    exact c.line_zero i x w
  have t := budget (t:=8) v c.alg E cost S (p.trans q.symm).le (M A) (le A aw) ph
    (fun i => M (G X Y (σ i))) (fun i => le _ (gw _ _ _)) z
  rw [eq A h,show finrank ℝ (A.map (T X Y))=count A-7 by have := costMap k ka aw;omega] at t
  refine lt_of_le_of_lt (sum_le_sum ?_) t
  intro i _
  rw [eq _ (ggen a _)]
  have u := costMap k (le_inf ka (kg X Y (σ i))) (inf_le_left.trans aw)
  exact le_trans (by omega : count (A ⊓ G X Y (σ i))-7 ≤ finrank ℝ ((A ⊓ G X Y (σ i) : Sub).map (T X Y)))
    (finrank_mono (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)))
end
end Seven53

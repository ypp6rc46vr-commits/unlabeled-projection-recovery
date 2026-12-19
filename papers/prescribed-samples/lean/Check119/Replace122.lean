import Check119.Cyclic122Final
import Check119.Cyclic122Main
import Check119.Cyclic122Extend

noncomputable section
namespace Replace122
open Cyclic122 Polynomial Finset M122Pre MeasureTheory
open scoped Classical
variable {m D r : ℕ} {T : Finset Node}

def back (c x : ℝ) : Node := if x=0 then none else some (x⁻¹+c)

theorem back_inj (c : ℝ) : Function.Injective (back c) := by
  intro x y e
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [back,hx,hy] at e ⊢; grind

theorem undo {c : ℕ} (u : some (c:ℝ) ∉ T) {z : Node} (h : z ∈ T) :
    back c (slide c z)=z := by
  cases z with
  | none => simp [back,slide]
  | some x =>
    have ne : x-(c:ℝ) ≠ 0 := sub_ne_zero.mpr (fun e => u (e ▸ h))
    simp [back,slide,ne]

def pull (D : ℕ) (c : ℝ) (p : Pol) : Pol :=
  (turn D 0 p).comp (X+C (-c))

theorem bound (c : ℝ) (p : Pol) (h : p.natDegree ≤ D) :
    (pull D c p).natDegree ≤ D := by
  simp only [pull,natDegree_comp,natDegree_X_add_C,mul_one]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [turn,coeff_reflect,←revAtFun_eq,revAtFun,if_neg hi.not_ge]
  exact coeff_eq_zero_of_natDegree_lt ((show (p.comp (X+C (0:ℝ))).natDegree ≤ D by
    simpa only [natDegree_comp,natDegree_X_add_C,mul_one] using h).trans_lt hi)

theorem read_zero (c x : ℝ) (p : Pol) (h : p.natDegree ≤ D) (z : eval x p=0) :
    read D (back c x) (pull D c p)=0 := by
  by_cases hx : x=0
  · subst x
    rw [back,if_pos rfl]
    change (pull D c p).coeff D = 0
    rcases Nat.eq_or_lt_of_le (bound c p h) with e|e
    · let t := turn D (0:ℝ) p
      have eq : t.natDegree = D := by
        simpa only [pull,natDegree_comp,natDegree_X_add_C,mul_one,t] using e
      rw [show (pull D c p).coeff D = (pull D c p).leadingCoeff by exact (congrArg (pull D c p).coeff e.symm).trans coeff_natDegree,pull,leadingCoeff_comp (by rw [natDegree_X_add_C];decide)]
      have l : t.leadingCoeff=0 := by
        rw [←coeff_natDegree,eq]
        simp [t,turn,coeff_reflect,revAt_le le_rfl,coeff_zero_eq_eval_zero,z]
      unfold t at l
      simp [l]
    · exact coeff_eq_zero_of_natDegree_lt e
  · rw [back,if_neg hx]
    change eval (x⁻¹+c) (pull D c p)=0
    have w := turn_zero (c:=0) h z (by simpa)
    simpa [pull,eval_comp] using w

theorem transfer (c : ℝ) {U : Finset ℝ} (h : ¬Works D (Affine U)) :
    ¬Works D (U.image (back c)) := by
  intro ok
  apply h
  intro p q hp hq e
  have rr : ∀ y ∈ U.image (back c), same
      (read D y ∘ (pull D c ∘ p)) (read D y ∘ (pull D c ∘ q)) := by
    intro y hy
    obtain ⟨x,b,rfl⟩ := mem_image.mp hy
    obtain ⟨g,t⟩ := e (some x) (mem_image_of_mem some b)
    refine ⟨g,fun i => ?_⟩
    have z := read_zero c x (p i-q (g i))
      ((natDegree_sub_le ..).trans (max_le (hp i) (hq _)))
      (by rw [eval_sub,sub_eq_zero];exact t i)
    simp only [Function.comp_apply,pull,turn_sub,sub_comp] at z ⊢
    cases b : back c x <;> rw [b] at z <;> simpa only [Cyclic122.read,coeff_sub,eval_sub,sub_eq_zero] using z
  obtain ⟨g,f⟩ := ok _ _ (fun i => bound c _ (hp i)) (fun i => bound c _ (hq i)) rr
  refine ⟨g,fun i => sub_eq_zero.mp ?_⟩
  have z : pull D c (p i-q (g i))=0 := by
    rw [pull,turn_sub,sub_comp,sub_eq_zero];exact f i
  rwa [pull,comp_X_add_C_eq_zero_iff,turn,reflect_eq_zero_iff,comp_X_add_C_eq_zero_iff] at z

theorem extend (hd : 2 ≤ D) (l : 3*D+1 ≤ m) (u : m ≤ 4*D)
    (t : T.card=2*D+2) : ∃ U : Finset Node,U.card=m ∧ T ⊆ U ∧ ¬Works D U := by
  obtain ⟨c,h⟩ := away T
  obtain ⟨W,⟨w,f⟩,s⟩ := extend_bad (T:=T.image (slide c)) hd (by omega : 2*D+2 ≤ m) u
    (by rw [card_image_of_injOn (slide_inj h),t])
  refine ⟨_,(card_image_of_injective W (back_inj c)).trans w,?_,transfer c f⟩
  intro z a
  exact mem_image.mpr ⟨_,s (mem_image_of_mem (slide c) a),undo h a⟩

def safe (D r : ℕ) (T : Finset Node) :=
  ∀ U : Finset Node, U.card=T.card → (T \ U).card ≤ r → Works D U

theorem obstruction (hd : 2 ≤ D) (l : 3*D+1 ≤ T.card) (u : T.card ≤ 4*D)
    (h : safe D r T) : r+2*D+3 ≤ T.card := by
  by_contra w
  obtain ⟨G,s,c⟩ := exists_subset_card_eq (s:=T) (by omega : 2*D+2 ≤ T.card)
  obtain ⟨U,a,b,f⟩ := extend hd l u c
  refine f (h U a ?_)
  have j := card_le_card (show T \ U ⊆ T \ G from sdiff_subset_sdiff (Subset.refl _) b)
  rw [card_sdiff_of_subset s] at j
  omega

theorem sufficient {G : Finset ℝ} (hd : 2 ≤ D) (l : 3*D+1 ≤ G.card)
    (f : Free ⊤ G) (hr : r+2*D+3 ≤ G.card) : safe D r (Affine G) := by
  intro U u dist
  by_contra bad
  rw [affine_card] at u
  have too := projective_rank hd (by omega : 3*D+1 ≤ U.card)
    (free_inter (S:=atFinite U) f) inter_subset_right bad
  have eq : Affine (G ∩ atFinite U) = Affine G ∩ U := by
    ext x
    cases x <;> simp [Affine]
  have z := card_sdiff_add_card_inter (Affine G) U
  rw [←eq,affine_card,affine_card] at z
  omega

theorem threshold (hd : 2 ≤ D) (l : 3*D+1 ≤ m) (u : m ≤ 4*D) :
    (∃ T : Finset Node,T.card=m ∧ safe D r T) ↔ r+2*D+3 ≤ m := by
  constructor
  · rintro ⟨T,rfl,h⟩
    exact obstruction hd l u h
  intro hr
  obtain ⟨x,h⟩ := (ae_generic ∅ (Fin m)).exists
  have a : (nodes x).card=m := by rw [nodes,card_image_of_injective _ h.injective,card_univ,Fintype.card_fin]
  refine ⟨_,(affine_card _).trans a,sufficient hd ?_ (free_of_independent h) ?_⟩ <;> omega
end Replace122
end

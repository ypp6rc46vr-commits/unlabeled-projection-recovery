import Check119.StocInput
open Finset Function OAUniform119
namespace StocInput119

variable {m n t u : ℕ} {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W]

theorem fiber (T : Finset (Fin m)) (x : W → Fin m → Q) (h : UniformOn T x)
    (g : ↥T → Q → ℚ) (b : ↥T → Q) :
    (∑ w, ∏ i : ↥T, g i (x w i.val)) =
      (count (project T x) b : ℚ) * ∏ i : ↥T, ∑ q, g i q := by
  rw [← sum_fiberwise univ (project T x), Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ _w ∈ univ.filter (fun w => project T x w = a), ∏ i : ↥T, g i (a i) := by
      apply sum_congr rfl
      intro w hw
      exact prod_congr rfl fun i _ => congrArg (g i) (congrFun (mem_filter.mp hw).2 i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,← h a b]; rfl

theorem average (T : Finset (Fin m)) (x : W → Fin m → Q) (h : UniformOn T x)
    (c : Channel Q n) (bal : Balanced c) (y : Fin m → Fin n) (b : ↥T → Q) :
    (n:ℚ)^T.card * (∑ w, ∏ i ∈ T,weight c (x w i) (y i)) = Fintype.card W := by
  have e (w : W) : (∏ i ∈ T,weight c (x w i) (y i)) =
      ∏ i : ↥T,weight c (x w i.val) (y i.val) :=
    prod_subtype T (p := (· ∈ T)) (fun _ => Iff.rfl) _
  simp_rw [e]
  rw [fiber T x h (fun i q => weight c q (y i.val)) b,mul_left_comm]
  have z : (n:ℚ)^T.card * (∏ i : ↥T, ∑ q, weight c q (y i.val)) =
      (Fintype.card Q:ℚ)^T.card := by
    have v := prod_congr (s₁ := (univ : Finset ↥T)) rfl (fun i _ => bal (y i.val))
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe] using v
  rw [z,mul_comm]
  exact_mod_cast projection_count T x h b

theorem hit_count (T : Finset (Fin m)) (Y : W → Fin m → Fin n) (a : ↥T → Fin n)
    (y : Fin m → Fin n) (hy : ∀ i : ↥T,y i = a i) :
    (count (project T Y) a : ℚ) = ∑ w, ∏ i ∈ T,hit (Y w i) (y i) := by
  have h (w : W) : (∀ i ∈ T, Y w i = y i) ↔ project T Y w = a :=
    ⟨fun e => funext fun i => (e i i.property).trans (hy i),
      fun e i hi => (congrFun e ⟨i,hi⟩).trans (hy ⟨i,hi⟩).symm⟩
  simp only [hit,prod_boole,h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,count]

def Strength (t : ℕ) (Y : W → Fin m → Fin n) :=
  ∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → Fin n,
    n^t * count (project T Y) a = Fintype.card W

theorem lift [Nonempty Q] (x : W → Fin m → Q)
    (h : ∀ T : Finset (Fin m),T.card = t → UniformOn T x)
    (c : Channel Q n) (bal : Balanced c) (hn : 0 < n)
    (um : u ≤ m) (few : ∀ w, (Active c (x w)).card ≤ u) :
    ∃ Y : W × Fin (Psize u t n) → Fin m → Fin n, Strength t Y := by
  choose z hz using fun w => fill_row c (x w) t hn um (few w)
  let Y := fun w : W × Fin (Psize u t n) => z w.1 w.2
  refine ⟨Y,?_⟩
  intro T hT a
  let y := fun i => if e : i ∈ T then a ⟨i,e⟩ else (⟨0,hn⟩:Fin n)
  have hy (i : ↥T) : y i = a i := by simp [y]
  have r : (n:ℚ)^T.card * count (project T Y) a = Fintype.card W * (Psize u t n : ℚ) := by
    rw [hit_count T Y a y hy,Fintype.sum_prod_type]
    change (n:ℚ)^T.card * (∑ w, ∑ r, ∏ i ∈ T,hit (z w r i) (y i)) = _
    simp_rw [fun w => hz w T hT.le y]
    rw [← mul_sum,mul_left_comm,average T x (h T hT) c bal y (Classical.arbitrary _),mul_comm]
  rw [hT] at r
  rw [Fintype.card_prod,Fintype.card_fin]
  exact_mod_cast r

theorem number {s : ℕ} (Y : W → Fin m → Fin n) (h : Strength t Y)
    (hs : Fintype.card W = s) :
    ∃ Z : Fin s → Fin m → Fin n, Strength t Z := by
  let e := (Fintype.equivFinOfCardEq hs).symm
  refine ⟨Y ∘ e,?_⟩
  intro T hT a
  have eq : count (project T (Y ∘ e)) a = count (project T Y) a := by
    apply card_equiv e
    intro i
    simp
    rfl
  rw [eq,h T hT,hs,Fintype.card_fin]

end StocInput119
#print axioms StocInput119.fiber
#print axioms StocInput119.average
#print axioms StocInput119.hit_count
#print axioms StocInput119.lift
#print axioms StocInput119.number

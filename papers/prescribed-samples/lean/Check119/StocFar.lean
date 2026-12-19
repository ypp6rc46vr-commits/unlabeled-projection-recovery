import Check119.StocTails

namespace StocTilt119
open Real Finset
variable {D Q I : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] {m h : ℕ}

def mismatches (x y : Fin m → D) := (univ.filter fun i => x i ≠ y i).card

def Near (h : ℕ) (x y : Fin m → D) : Prop :=
  |(mismatches x y:ℝ)/m - (1-1/(Fintype.card D:ℝ))| < 1/(h:ℝ)

def reject (m n h k : ℕ) : Bool :=
  decide (m*n + m*h ≤ k*n*h ∨ k*n*h + m*n ≤ m*h)

theorem numerical {k n : ℕ} (hn : 2 ≤ n) (hh : 4 ≤ h) :
    reject m n h k = true ↔ (m:ℝ)/h ≤ |(k:ℝ)-m/(n:ℝ)| := by
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [reject,decide_eq_true_eq,le_abs]
  apply or_congr
  · field_simp
    constructor
    · intro g
      have q : (m:ℝ)*n+m*h ≤ (k:ℝ)*n*h := by exact_mod_cast g
      linarith
    · intro g
      have q : (m:ℝ)*n+m*h ≤ (k:ℝ)*n*h := by linarith
      exact_mod_cast q
  · field_simp
    constructor
    · intro g
      have q : (k:ℝ)*n*h+m*n ≤ (m:ℝ)*h := by exact_mod_cast g
      linarith
    · intro g
      have q : (k:ℝ)*n*h+m*n ≤ (m:ℝ)*h := by linarith
      exact_mod_cast q

omit [AddCommGroup D] in
theorem rejected (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h) (x y : Fin m → D) :
    reject m (Fintype.card D) h (univ.filter fun j => x j = y j).card = true ↔
      (m:ℝ)/h ≤ |delta x y| := by
  rw [numerical hn hh,delta,sum_sub_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one_div]

omit [AddCommGroup D] in
theorem delta_eq (x y : Fin m → D) :
    delta x y = (m:ℝ)-mismatches x y - m/(Fintype.card D:ℝ) := by
  rw [delta,sum_sub_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
  have e : ((univ.filter fun j => x j = y j).card:ℝ) + mismatches x y = m := by
    unfold mismatches
    exact_mod_cast ((filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => x i = y i)).trans
      (card_univ.trans (Fintype.card_fin _)))
  linarith

omit [AddCommGroup D] in
theorem near_iff (hm : 0 < m) (x y : Fin m → D) :
    Near h x y ↔ |delta x y| < (m:ℝ)/h := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Near,delta_eq,show (mismatches x y:ℝ)/m - (1-1/(Fintype.card D:ℝ)) =
    -((m:ℝ)-mismatches x y-m/(Fintype.card D:ℝ))/m by field_simp; ring,
    abs_div,abs_neg,abs_of_pos mp,div_lt_iff₀ mp]
  ring_nf

omit [AddCommGroup D] [Fintype I] in
theorem simple (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h) {R : I → Fin m → D}
    (near : ∀ i j, i ≠ j → Near h (R i) (R j)) :
    Function.Injective R := by
  intro i j e
  by_contra ne
  have a := near i j ne
  rw [Near,e,show mismatches (R j) (R j) = 0 by simp [mismatches],Nat.cast_zero,zero_div,zero_sub,
    abs_neg] at a
  have b := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ Fintype.card D by exact_mod_cast hn)
  have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ h by exact_mod_cast hh)
  linarith [le_abs_self (1-1/(Fintype.card D:ℝ))]

def fail (h : ℕ) (X : I → Fin m → D) (tag : I → Fin m → Q) (ij : I × I)
    (f : Fin m → Q → D) : Prop :=
  (if ij.1 = ij.2 then false else
    reject m (Fintype.card D) h (univ.filter fun j =>
      X ij.1 j + f j (tag ij.1 j) = X ij.2 j + f j (tag ij.2 j)).card) = true

instance (X : I → Fin m → D) (tag : I → Fin m → Q) (ij : I × I) :
    DecidablePred (fail h X tag ij) := fun f => by unfold fail; infer_instance

omit [Fintype Q] [DecidableEq Q] [Fintype I] in
theorem fail_iff (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h)
    (X : I → Fin m → D) (tag : I → Fin m → Q) (i j : I) (f : Fin m → Q → D) :
    fail h X tag (i,j) f ↔ i ≠ j ∧
      (m:ℝ)/h ≤ |delta (shifted (X i) (tag i) f) (shifted (X j) (tag j) f)| := by
  rw [← rejected hn hh]
  by_cases e : i=j <;> simp [e,fail,shifted]

theorem initial (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h) (pos : 0 < Fintype.card I)
    (cut : (2*(Fintype.card I)^2)^(16*h^2) < Fintype.card D ^ m)
    (X : I → Fin m → D) (tag : I → Fin m → Q)
    (agree : ∀ i j, i ≠ j → 4*h*(univ.filter fun k => tag i k = tag j k).card ≤ m) :
    (∑ i, ((univ.filter (fail h X tag i)).card:ℝ)) < (Fintype.card (Fin m → Q → D):ℝ) :=
  failure_sum hn hh pos cut X tag agree _ (fun i j f => (fail_iff hn hh X tag i j f).mp)

theorem separate (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h) (hm : 0 < m)
    (pos : 0 < Fintype.card I) (cut : (2*(Fintype.card I)^2)^(16*h^2) < Fintype.card D ^ m)
    (X : I → Fin m → D) (tag : I → Fin m → Q)
    (agree : ∀ i j, i ≠ j → 4*h*(univ.filter fun k => tag i k = tag j k).card ≤ m) :
    ∃ f : Fin m → Q → D, ∀ i j, i ≠ j → Near h (shifted (X i) (tag i) f) (shifted (X j) (tag j) f) := by
  obtain ⟨f,hf⟩ := StocExpose119.avoid _ (initial hn hh pos cut X tag agree)
  refine ⟨f,fun i j ne => (near_iff hm _ _).mpr (lt_of_not_ge ?_)⟩
  exact fun g => hf (i,j) ((fail_iff hn hh X tag i j f).mpr ⟨ne,g⟩)

end StocTilt119
#print axioms StocTilt119.numerical
#print axioms StocTilt119.rejected
#print axioms StocTilt119.delta_eq
#print axioms StocTilt119.near_iff
#print axioms StocTilt119.simple
#print axioms StocTilt119.fail_iff
#print axioms StocTilt119.initial
#print axioms StocTilt119.separate

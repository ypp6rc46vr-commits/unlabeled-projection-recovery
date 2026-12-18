import Check119.Flag50First
namespace Flag50.Bad
open Ent50 Finset
open scoped Classical
variable {s d n : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} (a : Bad v s)

theorem part (alg : AlgebraicIndependent ℚ v) (m : s+1 ≤ n) (g : Finset I)
    (E : Finset (J s)) (e : E.Nonempty)
    (stab : ∀ i ∈ g,∀ j ∈ E,a.flip i j ∈ E) :
    (g.card:ℝ) ≤ (d+C n) * Real.logb 2 (E.card) := by
  let X (j : E) := a.points j
  let U (i : g) := a.U i
  have inc (j : E) : X j ∈ Submodule.span ℚ a.T := a.inside j
  have q : Budget (pack _ X inc) U (d+C n) := by
    intro A h
    have b := a.feasible alg m A h
    unfold slack at *
    apply sub_nonneg.mpr
    change (∑ i : g, dim (a.U i.val ⊓ A)) ≤ _
    rw [← sum_subtype g (p:=fun i => i ∈ g) (fun i => Iff.rfl) (fun i => dim (a.U i ⊓ A))]
    apply le_trans _ (sub_nonneg.mp b)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => Nat.cast_nonneg _)
  haveI : Nonempty E := ⟨⟨_,e.choose_spec⟩⟩
  have one (i : g) : 1 ≤ f X (U i) := by
    let p : Equiv.Perm E := (a.flip i).subtypeEquiv (fun x => ⟨stab i i.property x,fun h => by
      simpa only [a.inv] using stab i i.property _ h⟩)
    exact f_pair X _ p (fun j => a.paired i j) (fun j => a.ne i j)
  have bp := add_nonneg (Nat.cast_nonneg (α:=ℝ) d) (cpos n)
  have u := (total a.T X inc U _ q one bp).trans (mul_le_mul_of_nonneg_left (f_le X ⊤) bp)
  rwa [Fintype.card_coe,Fintype.card_coe] at u

theorem connected (alg : AlgebraicIndependent ℚ v) (m : s+1=n) (g : Finset I)
    (many : (d+C n)*(L n-1) < g.card) (P : J s → Prop)
    (init : ∃ j,P j) (step : ∀ i ∈ g,∀ j,P j → P (a.flip i j)) : ∀ j,P j := by
  have big (E : Finset (J s)) (e : E.Nonempty)
      (stab : ∀ i ∈ g,∀ j ∈ E,a.flip i j ∈ E) : n < E.card := by
    by_contra! small
    have en : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr e
    have hn : 0 < N n := by unfold N;rw [←m];positivity
    have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) en
      (show (E.card:ℝ) ≤ N n/2 by unfold N;linarith [Nat.cast_le (α:=ℝ) |>.mpr small])
    rw [Real.logb_div hn.ne' (by norm_num),log_two] at log
    exact many.not_ge ((a.part alg m.le g E e stab).trans
      (mul_le_mul_of_nonneg_left log (add_nonneg (Nat.cast_nonneg _) (cpos n))))
  let E := univ.filter P
  have mem (j) : j ∈ E ↔ P j := by simp [E]
  have stab : ∀ i ∈ g,∀ j ∈ E,a.flip i j ∈ E :=
    fun i h j x => (mem _).mpr (step i h j ((mem _).mp x))
  obtain ⟨x,hx⟩ := init
  have u := big E ⟨x,(mem _).mpr hx⟩ stab
  intro j
  by_contra no
  have w := big Eᶜ ⟨j,mem_compl.mpr (fun t => no ((mem _).mp t))⟩ (by
    intro i hi k hk
    apply mem_compl.mpr
    intro t
    exact mem_compl.mp hk (by simpa only [a.inv] using stab i hi _ t))
  rw [card_compl,Flag50.card] at w
  omega
end Flag50.Bad

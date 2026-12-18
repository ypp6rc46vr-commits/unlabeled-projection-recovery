import Check119.Split50Connect
import Check119.Flag50Near
import Check119.Ent50Block
namespace Flag50.Bad
open Ent50 Finset
open scoped Classical
variable {s d n : ℕ} {I : Type} [Fintype I] {v : I × Fin d → ℝ} (a : Bad v s)

structure Rigid (g : Finset I) (H : S (P50.Vec d)) : Prop where
  inj : Function.Injective a.points
  pos : 0 < f a.points H
  conn : ∀ P : J s → Prop,(∃ j,P j) → (∀ i ∈ g,∀ j,P j → P (a.flip i j)) → ∀ j,P j
  rows : ∀ i ∈ g, (∀ j k,a.points j-a.points k ∈ H → k=j ∨ k=a.flip i j) ∨
    (∀ j k,a.points j-a.points k ∈ H → a.points j - a.points (a.flip i j) = a.points k - a.points (a.flip i k))

theorem rigid (hn : 2 ≤ n) (alg : AlgebraicIndependent ℚ v)
    (le : s+1 ≤ n) (many : cutoff d n < Fintype.card I) :
    s+1=n ∧ ∃ g H,a.Rigid g H := by
  obtain ⟨eq,inj⟩ := distinct hn a alg le many
  have nc : (Fintype.card (J s):ℝ)=N n := by rw [card,eq,N];push_cast;rfl
  have top : a.c.f ⊤ = L n := by
    change f a.points ⊤ = L n
    rw [f_top,injective_zero _ inj,nc,sub_zero];rfl
  have hN := size hn
  have nz : 0 < N n := by linarith
  have dz : 0 < N n-2 := by linarith
  have bp := bpos hn
  have p : 1/B n*(N n-2) = 1/N n := by unfold B;field_simp
  have en : 1/B n*(N n-2)*(N n-2) < a.c.f ⊤ := by
    rw [p,top,one_div,←div_eq_inv_mul]
    exact lt_of_lt_of_le ((div_lt_iff₀ nz).mpr (by linarith : N n-2 < 2*N n)) (length hn)
  have bound : ∀ A,a.c.good A → dim A ≤ N n-2 := by
    intro A h
    apply (rank_bound _ _ a.inside A h).trans
    unfold N dim
    rw [←eq];push_cast
    linarith [show (↑(Module.finrank ℝ (Submodule.span ℝ a.T)):ℝ) ≤ 2*s by exact_mod_cast a.rank]
  obtain ⟨H,t,pos,sum,small⟩ := near a.c a.U (d+C n) (a.feasible alg le) (N n-2)
    (1/B n) (by positivity) bound en
  rw [top] at sum
  have k := keep t bp many (fun i => (a.one i).trans (small i).1) sum
  let g := univ.filter fun i => t i < 1+1/B n
  refine ⟨eq,g,H,inj,pos,a.connected alg eq g k,?_⟩
  intro i hi
  have low : t i < 1+1/B n := (mem_filter.mp hi).2
  obtain ⟨r,u⟩ := (small i).2 low (a.one i)
  rcases r with r|r
  · left
    have cost : f a.points (a.U i) < 1+1/(Fintype.card (J s):ℝ) := by
      rw [nc]
      exact ((small i).1.trans_lt low).trans_le (add_le_add le_rfl (penalty hN).2.1)
    exact fun j k h => (exact_pair a.points _ inj _ (a.inv i) (a.paired i) (a.ne i) cost j k).mp (r h)
  right
  rw [p,←nc] at u
  exact rigid_shift _ _ _ r _ (a.paired i) (a.ne i) u
end Flag50.Bad

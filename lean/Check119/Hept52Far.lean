import Check119.Hept52Base
import Check119.P50PermDim
namespace Hept52
open P50 Finset
variable {I : Type} [Fintype I] {d : ℕ} {σ : I → Perm 6}

noncomputable def meet (g h : Perm 6) := count (L g ⊓ L h)
theorem fixed_size (p : Perm 6) : (P50Perm.fixes p).card + p.cycleType.sum = 7 := by
  rw [Equiv.Perm.sum_cycleType]
  have a : p.support = univ.filter (fun x => ¬p x = x) := by ext; simp
  rw [a,P50Perm.fixes,filter_card_add_filter_neg_card_eq_card,card_univ,Fintype.card_fin]

def buys (g h : P50.Perm 6) := (univ.filter (fun i => g i=h i)).card

theorem buys_bound (g h : P50.Perm 6) : 2*meet g h ≤ 7 + buys g h := by
  let p := g⁻¹*h
  have e : buys g h = (P50Perm.fixes p).card := by
    unfold buys P50Perm.fixes
    apply congrArg Finset.card
    ext x
    simp only [p,mem_filter,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq]
    rw [eq_comm (a:=g x)]
  have z : meet g h = p.cycleType.card + (P50Perm.fixes p).card := P50Perm.dim_joint g h
  have a := fixed_size p
  have b := P50Perm.double_le p.cycleType fun _ t => Equiv.Perm.two_le_of_mem_cycleType t
  omega

theorem buys_total (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (g : P50.Perm 6) : ∑ i ∈ S, buys g (σ i) ≤ 7*(d-1) := by
  calc
    _ = ∑ i ∈ S, ∑ x, if σ i x=g x then 1 else 0 := by simp [buys,eq_comm]
    _ = ∑ x, (S.filter (fun i => σ i x=g x)).card := by rw [sum_comm];simp
    _ ≤ ∑ _x : Fin 7, (d-1) := sum_le_sum fun x _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (edge x _)
    _ = _ := by simp

theorem far (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (t : ℕ) (big : 7*(d-1)<(2*t-5)*(S.card-1)+7) (ne : S.Nonempty) :
    ∃ i ∈ S,∃ j ∈ S,meet (σ i) (σ j) ≤ t := by
  classical
  obtain ⟨i,hi⟩ := ne
  by_contra! no
  have w : ∑ _j ∈ S.erase i,(2*t-5) ≤ ∑ j ∈ S.erase i,buys (σ i) (σ j) := by
    apply sum_le_sum
    intro j hj
    have := no i hi j (mem_of_mem_erase hj)
    have := buys_bound (σ i) (σ j)
    omega
  rw [sum_const,smul_eq_mul,card_erase_of_mem hi,mul_comm] at w
  have h := buys_total edge S (σ i)
  rw [←sum_erase_add _ _ hi,show buys (σ i) (σ i)=7 by simp [buys]] at h
  omega
end Hept52

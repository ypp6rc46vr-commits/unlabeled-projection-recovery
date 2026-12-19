import Check119.StocInputLift
open Finset OARandom119 OAFallback119 OAUniform119 StocSize119
namespace StocInput119
variable {m n t u : ℕ} {Q W : Type} [Fintype Q] [AddCommGroup Q] [Fintype W]

theorem fixed_count (x : Fin m → Q) (E : Finset Q) (J : Finset (Fin m)) :
    bad (fun z : Fin m → Q => ∀ i ∈ J,x i + z i ∈ E) =
      E.card^J.card * Fintype.card Q ^ (m-J.card) := by
  classical
  let f := fun i => if i ∈ J then E else (univ : Finset Q)
  have h : bad (fun z : Fin m → Q => ∀ i ∈ J,x i + z i ∈ E) = (Fintype.piFinset f).card := by
    apply card_equiv (Equiv.addLeft x)
    intro z
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,Equiv.coe_addLeft,Pi.add_apply]
    constructor
    · intro hz i
      by_cases h : i ∈ J
      · simpa only [f,if_pos h] using hz i h
      · simp [f,h]
    · intro hz i hi
      simpa only [f,if_pos hi] using hz i
  rw [h,Fintype.card_piFinset]
  simp only [f,apply_ite Finset.card,card_univ,prod_ite,prod_const,filter_mem_eq_inter,
    univ_inter]
  have z : (univ.filter fun i => i ∉ J).card = m-J.card := by
    have e : (univ.filter fun i => i ∉ J) = Jᶜ := by ext; simp
    rw [e,card_compl,Fintype.card_fin]
  rw [z]

theorem good_shift [DecidableEq Q] (x : W → Fin m → Q) (E : Finset Q)
    (bound : Fintype.card W * m.choose (u+1) * E.card^(u+1) < Fintype.card Q^(u+1)) :
    ∃ z : Fin m → Q, ∀ w,(univ.filter fun i => x w i + z i ∈ E).card ≤ u := by
  by_cases h : m ≤ u
  · exact ⟨0,fun _ => (card_le_univ _).trans (by simpa)⟩
  let S := (univ : Finset W) ×ˢ ((univ : Finset (Fin m)).powersetCard (u+1))
  let B := fun z : Fin m → Q => ∃ w,u < (univ.filter fun i => x w i + z i ∈ E).card
  let H := fun y : W × Finset (Fin m) => fun z : Fin m → Q => ∀ i ∈ y.2,x y.1 i + z i ∈ E
  have b : bad B ≤ S.card * (E.card^(u+1)*Fintype.card Q^(m-(u+1))) := by
    rw [← one_mul (bad B)]
    refine bad_union S B H _ _ ?_ ?_
    · rintro z ⟨w,hw⟩
      obtain ⟨J,hj,sz⟩ := exists_subset_card_eq hw
      exact ⟨(w,J),mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩,
        fun _ hi => (mem_filter.mp (hj hi)).2⟩
    · intro y hy
      rw [one_mul,show bad (H y) = _ from fixed_count (x y.1) E y.2,
        (mem_powersetCard.mp (mem_product.mp hy).2).2]
  by_contra! fail
  have e : bad B = Fintype.card (Fin m → Q) := bad_all _ fail
  rw [e,Fintype.card_fun,Fintype.card_fin,show S = _ from rfl,card_product,card_univ,
    card_powersetCard,card_univ,Fintype.card_fin,← mul_assoc] at b
  have c := Nat.mul_lt_mul_of_pos_right bound
    (Nat.pow_pos (Fintype.card_pos (α := Q)) (n := m-(u+1)))
  rw [← pow_add,Nat.add_sub_of_le (by omega : u+1 ≤ m)] at c
  exact c.not_ge b

def bits (m n t : ℕ) := L m n t*t + Nat.clog 2 (m.choose t) + 1
def limit (m n t : ℕ) := min m (2*L m n t*t)

theorem numerical (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n) :
    let j := 2*L m n t*t+1
    2^bits m n t * m.choose j * (4*n)^j < (2^L m n t)^j := by
  intro j
  let q := 2^L m n t
  have ql : 64*n*m ≤ q*t := (up_bounds _ _ ht).1.trans (Nat.mul_le_mul_right _
    (Nat.le_pow_clog (by decide : 1 < 2) _))
  have lp : 0 < L m n t := Nat.clog_pos (by decide : 1 < 2) (by
    apply Nat.le_of_mul_le_mul_right _ ht
    exact (Nat.mul_le_mul (by omega : 2 ≤ 64*n) hm).trans (up_bounds _ _ ht).1)
  have choose : m.choose t ≤ q^t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ht (n := t))
    rw [← mul_pow]
    exact (OADistance119.choose_power m t).trans
      (Nat.pow_le_pow_left ((Nat.mul_le_mul_right m (by omega : 3 ≤ 64*n)).trans ql) t)
  have bit_le : bits m n t ≤ j := by
    unfold q at choose
    rw [← pow_mul] at choose
    have e := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr choose
    unfold bits
    dsimp [j]
    rw [mul_assoc]
    omega
  have tj : t ≤ j := (Nat.le_mul_of_pos_left t (by omega : 0 < 2*L m n t)).trans
    (Nat.le_succ _)
  have s : 2*(3*m)*(4*n) < q*j := by
    calc
      _ = 24*n*m := by ring
      _ < 64*n*m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ q*j := ql.trans (Nat.mul_le_mul_left q tj)
  have jp : 0 < j := ht.trans tj
  apply Nat.lt_of_mul_lt_mul_right (a:=j^j)
  calc
    _ = 2^bits m n t * (m.choose j*j^j) * (4*n)^j := by ring
    _ ≤ 2^j * (3*m)^j * (4*n)^j := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) bit_le) (OADistance119.choose_power m j))
    _ < q^j*j^j := by rw [← mul_pow,← mul_pow,← mul_pow]; exact Nat.pow_lt_pow_left s jp.ne'

end StocInput119

namespace StocInput119
variable {Q W : Type} [Fintype Q] [DecidableEq Q] [AddCommGroup Q] [Fintype W] {m n t : ℕ}

theorem shifted (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n)
    (hq : Fintype.card Q = 2^L m n t) (hw : Fintype.card W = 2^bits m n t)
    (x : W → Fin m → Q) (h : ∀ T : Finset (Fin m),T.card = t → UniformOn T x)
    (c : Channel Q n) (small : (univ.filter fun q => c.a q ≠ c.b q).card ≤ 4*n) :
    ∃ z : Fin m → Q, (∀ T : Finset (Fin m),T.card = t →
      UniformOn T (fun w i => x w i + z i)) ∧
      ∀ w, (Active c (fun i => x w i + z i)).card ≤ limit m n t := by
  let E := univ.filter fun q => c.a q ≠ c.b q
  have lt : Fintype.card W * m.choose (2*L m n t*t+1) * E.card^(2*L m n t*t+1) <
      Fintype.card Q^(2*L m n t*t+1) := by
    rw [hq,hw]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)).trans_lt (numerical ht hm hn)
  obtain ⟨z,hz⟩ := good_shift x E lt
  refine ⟨z,?_,?_⟩
  · intro T hT a b
    let e := fun i => Equiv.addRight (z i)
    change count (project T (fun w i => e i (x w i))) a =
      count (project T (fun w i => e i (x w i))) b
    rw [relabel T x e a,relabel T x e b]
    exact h T hT _ _
  · intro w
    exact le_min ((card_le_univ _).trans_eq (Fintype.card_fin _))
      (by simpa [Active,E] using hz w)

end StocInput119
#print axioms StocInput119.fixed_count
#print axioms StocInput119.good_shift
#print axioms StocInput119.numerical
#print axioms StocInput119.shifted

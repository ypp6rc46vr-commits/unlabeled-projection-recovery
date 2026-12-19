import Check119.StocStart
import Check119.StocSelect
import Check119.StocTag

namespace StocArrays119
open StocTilt119 StocInput119 StocSize119 OAUniform119 OATransferMargin119 Finset

def Close {m n N : ℕ} (h : ℕ) (R : Fin N → Fin m → Fin n) :=
  ∀ i j, i ≠ j → Near h (R i) (R j)

theorem number {m n t h N : ℕ} {I : Type} [Fintype I]
    (hn : 2 ≤ n) (hh : 4 ≤ h) (R : I → Fin m → Fin n) (size : Fintype.card I = N)
    (hu : ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → Fin n,
      n^t * count (project J R) a = N)
    (far : ∀ i j, i ≠ j → Near h (R i) (R j)) :
    ∃ Y : Fin N → Fin m → Fin n, OAAny119.Spec t Y ∧ Close h Y := by
  classical
  let e : Fin N ≃ I := Fintype.equivOfCardEq ((Fintype.card_fin _).trans size.symm)
  refine ⟨R ∘ e,⟨(simple (by simpa using hn : 2 ≤ Fintype.card (Fin n)) hh far).comp
    e.injective,?_⟩,fun i j ne => far _ _ (e.injective.ne ne)⟩
  intro J hJ a
  refine Eq.trans ?_ (hu J hJ a)
  congr 1
  apply card_equiv e
  intro i
  simp only [mem_filter,mem_univ,true_and]
  rfl

theorem join {m n t S h : ℕ} (ht : 1 ≤ t) (hn : 2 ≤ n) (hh : 4 ≤ h)
    (hp : n ≤ S) (hm : 512*h*t ≤ m)
    (cut : (2*(S*tags m t S h)^2)^(16*h^2) < n^m)
    (X : Fin S → Fin m → Fin n) (hu : Strength t X) :
    ∃ R : Fin (S*tags m t S h) → Fin m → Fin n, OAAny119.Spec t R ∧ Close h R := by
  classical
  letI : NeZero n := ⟨by omega⟩
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  let T := Nat.clog 2 S
  let b := width h T m
  let a := up T b
  let B := block m t T h
  let l := 8*(a+t)
  let Q := GaloisField 2 b
  letI : Fintype Q := Fintype.ofFinite _
  have hb : 0 < b := width_pos hh T m
  have hq : Fintype.card Q = 2^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ hb.ne'
  have hs : S ≤ 2^T := Nat.le_pow_clog (by decide : 1 < 2) _
  have hbT : 256*h*T ≤ b*m :=
    (up_bounds _ _ mp).1.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  let k := dim (Fintype.card Q) B t
  have unif : ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → Fin n,
       Fintype.card (Fin n)^t * count (project J X) a = S := by
    simpa only [Strength,Fintype.card_fin] using hu
  let M := StocTag119.selected (Fintype.equivFin Q) B t l k a
  obtain ⟨pos,w,_,_,agree,mult⟩ := StocTag119.tag_core (Fintype.equivFin Q) X T b ht hh hb hq hs
    hm hbT (a:=a) rfl (B:=B) rfl (l:=l) rfl unif (le_max_left _ _) (k:=k) rfl
  let I := Fin S × (Fin k → Q)
  let Y := fun i : I => X i.1
  let tag := extended M w m pos
  have size : Fintype.card I = S * Fintype.card Q ^ k := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have eq : tags m t S h = Fintype.card Q ^ k := by
    unfold k dim
    rw [hq]
    rfl
  rw [eq] at cut ⊢
  have lo : Fintype.card Q ≤ Fintype.card Q ^ k := by
    have kt : 1 ≤ k := ht.trans (Nat.le_add_right _ _)
    simpa only [pow_one] using Nat.pow_le_pow_right (Fintype.card_pos (α:=Q)) kt
  have ds : Fintype.card (Fin n) ≤ Fintype.card I := by
    rw [Fintype.card_fin,size]
    exact hp.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos Fintype.card_pos))
  have qs : Fintype.card Q ≤ Fintype.card I := by
    rw [size]
    exact lo.trans (Nat.le_mul_of_pos_left _ (by omega))
  have ok := choose_near (by simpa using hn : 2 ≤ Fintype.card (Fin n)) hh mp ds qs
    (by rw [size,Fintype.card_fin]; exact cut) Y tag agree (Fintype.equivFin _) (Fintype.equivFin _)
  let z := chooseShift h Y tag (Fintype.equivFin _) (Fintype.equivFin _)
  apply number hn hh _ size _ ok.1
  simpa only [Fintype.card_fin] using mult z.1
end StocArrays119
#print axioms StocArrays119.number
#print axioms StocArrays119.join

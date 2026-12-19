import Check119.OATransferRank
import Check119.OAStored
open Finset Function Matrix OAUniform119 OATransferMargin119 OARankStep119 OARankDP119
open OAStored119 OAEnumerate119

namespace StocTag119
variable {B t l : ℕ}

abbrev Checks (B t l : ℕ) := Subsets B t ⊕ Subsets B l

def size (k a : ℕ) : Checks B t l → ℕ :=
  Sum.elim (fun _ => k) (fun _ => k+a)

def target (k a : ℕ) : Checks B t l → ℕ :=
  Sum.elim (fun _ => t) (fun _ => k+a)

def top (k a : ℕ) : Fin k ↪ Fin (k+a) :=
  ⟨fun i => finSumFinEquiv (Sum.inl i),finSumFinEquiv.injective.comp Sum.inl_injective⟩

def rows (k a : ℕ) (j : Checks B t l) : Fin (size k a j) ↪ Fin (k+a) :=
  match j with
  | .inl _ => top k a
  | .inr _ => Embedding.refl _

def cols : Checks B t l → Fin B → Bool :=
  Sum.elim (fun a i => decide (i ∈ a.val)) (fun a i => decide (i ∈ a.val))

theorem left (s : Subsets B t) :
    cols (Sum.inl s : Checks B t l) = mark (fun i : ↥s.val => i.val) := by
  funext i
  simp [cols,mark]

theorem right (s : Subsets B l) :
    cols (Sum.inr s : Checks B t l) = mark (fun i : ↥s.val => i.val) := by
  funext i
  simp [cols,mark]

variable {Q : Type} [Field Q] [Fintype Q] {k a h : ℕ}

theorem start (ht : 1 ≤ t) (hh : 4 ≤ h) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t))
    (hq : h^64 ≤ Fintype.card Q) (hk : k = dim (Fintype.card Q) B t) :
    potential (Q:=Q) (H:=Fin (k+a)) (target k a)
      (fun j => (⊥ : Space (Fin (size k a j)) Q)) (cols (B:=B) (t:=t) (l:=l)) <
      Fintype.card (Fin (k+a) → Q) ^ B := by
  obtain ⟨tk,kl,num⟩ := parameters ht hh hB hl hq hk
  refine initial Q (rows k a) (target k a) cols (k-t) (l-(k+a)) ?_ ?_ ?_
  · intro j
    rw [left,width_mark Subtype.val_injective,subset_size,Fintype.card_fin]
    simp [target,size]
    omega
  · intro j
    rw [right,width_mark Subtype.val_injective,subset_size,Fintype.card_fin]
    simp [target,size]
    omega
  rw [subset_count,subset_count]
  exact num

variable [DecidableEq Q] (e : Q ≃ Fin (Fintype.card Q))

def storeCols (B t l k a : ℕ) :=
  assemble (rows k a) (target k a) (tests B t l) 0 (vectors e (k+a)) B cols

def selected (B t l k a : ℕ) : Matrix (Fin k ⊕ Fin a) (Fin B) Q :=
  let data := storeCols e B t l k a
  Matrix.of fun i j => data.cols j (finSumFinEquiv i)

theorem tags_matrix (ht : 1 ≤ t) (hh : 4 ≤ h) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t))
    (hq : h^64 ≤ Fintype.card Q) (hk : k = dim (Fintype.card Q) B t) :
    let M := selected e B t l k a
    (∀ J : Finset (Fin B), J.card = t →
       ((topRows M).submatrix id ((↑) : ↥J → Fin B)).rank = t) ∧
    (∀ J : Finset (Fin B), J.card = l →
       (M.submatrix id ((↑) : ↥J → Fin B)).rank = k + a) := by
  let w := (storeCols e B t l k a).cols
  have good (j : Checks B t l) :
      (Matrix.of (fun (i : Fin (size k a j)) (u : {j' // cols j j' = true}) =>
        w u.val (rows k a j i))).rank = target k a j := by
    simp only [w,storeCols,assemble_eq]
    exact matrix_correct (rows k a) (target k a) (tests B t l) 0 (vectors e (k+a))
      (tests_complete _ _ _) (fun c => List.mem_cons_of_mem _ (vectors_mem _ _ c))
      B cols (start ht hh hB hl hq hk) j
  constructor
  · intro J hj
    let s : Subsets B t := ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hj⟩⟩
    have g := good (.inl s)
    rw [left] at g
    exact (unmark (β := fun j : ↥J => j.val) Subtype.val_injective
      (fun j i => w j (top k a i))).trans g
  · intro J hj
    let s : Subsets B l := ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hj⟩⟩
    have g := good (.inr s)
    rw [right] at g
    have z := (unmark (β := fun j : ↥J => j.val) Subtype.val_injective w).trans g
    exact (Matrix.rank_submatrix (Matrix.of fun i (j : ↥J) => w j.val i)
      finSumFinEquiv (Equiv.refl _)).trans z

end StocTag119
#print axioms StocTag119.left
#print axioms StocTag119.right
#print axioms StocTag119.start
#print axioms StocTag119.tags_matrix

namespace StocTag119
variable {m t h a B l S k : ℕ} {Q D : Type} [Field Q] [Fintype Q] [DecidableEq Q]
  [AddCommGroup D] [Fintype D] [DecidableEq D] (e : Q ≃ Fin (Fintype.card Q))

def label (cap : S ≤ Fintype.card Q ^ a) (i : Fin S) :=
  (((Equiv.refl (Fin a)).arrowCongr e).trans finFunctionFinEquiv).symm (Fin.castLE cap i)

omit [Field Q] [DecidableEq Q] in
theorem label_injective (cap : S ≤ Fintype.card Q ^ a) :
    Injective (label e cap) := by
  intro i j h
  exact (Fin.castLEEmb cap).injective
    ((((Equiv.refl (Fin a)).arrowCongr e).trans finFunctionFinEquiv).symm.injective h)

theorem transfer_explicit (X : Fin S → Fin m → D)
    (ht : 1 ≤ t) (hh : 4 ≤ h)
    (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t))
    (high : h^64 ≤ Fintype.card Q) (hk : k = dim (Fintype.card Q) B t)
    (pos : 0 < B) (le : B ≤ m) (cap : S ≤ Fintype.card Q ^ a)
    (hu : ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
       Fintype.card D ^ t * count (project J X) a = S) :
    let M := selected e B t l k a
    let w := label e cap
    Injective w ∧ Injective (extended M w m pos) ∧
      (∀ p r, p ≠ r →
        4*h*(univ.filter fun j => extended M w m pos p j = extended M w m pos r j).card ≤ m) ∧
      (∀ f : Fin m → Q → D, ∀ J : Finset (Fin m), J.card = t → ∀ u : ↥J → D,
        Fintype.card D ^ t * count (project J (fun p j => X p.1 j + f j (extended M w m pos p j))) u =
          S * Fintype.card Q ^ k) := by
  intro M w
  obtain ⟨hg,hM⟩ := tags_matrix e ht hh hB hl high hk
  have hw := label_injective e cap
  have he : B = 8*h*l := by rw [hB,hl]; ring
  have hM' (T : Finset (Fin B)) (hT : T.card = l) :
      (M.submatrix id ((↑) : ↥T → Fin B)).rank = Fintype.card (Fin k ⊕ Fin a) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact hM T hT
  refine ⟨hw,extended_injective M w hw m pos le he hM',
    extended_agree M w hw m pos le he hM',?_⟩
  have uni (J : Finset (Fin m)) (hJ : J.card = t) : UniformOn J X :=
    fun a b => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos Fintype.card_pos)
      ((hu J hJ a).trans (hu J hJ b).symm)
  have tb : t ≤ B := by
    rw [hB]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  intro f J hJ u
  simpa only [Fintype.card_fin] using
    tags_count X (topRows M) (bottomRows M) w (period m pos) f t
      (by rwa [Fintype.card_fin]) uni (fun T hT => (hg T hT).trans hT.symm) J hJ u

theorem tag_core (X : Fin S → Fin m → D)
    (T b : ℕ) (ht : 1 ≤ t) (hh : 4 ≤ h) (hb : 0 < b)
    (hq : Fintype.card Q = 2^b) (hs : S ≤ 2^T) (hm : 512*h*t ≤ m) (hbT : 256*h*T ≤ b*m)
    (ha : a = (T+b-1)/b) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t))
    (hu : ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
       Fintype.card D ^ t * count (project J X) a = S)
    (big : 64*Nat.clog 2 h ≤ b) (hk : k = dim (Fintype.card Q) B t) :
    let M := selected e B t l k a
    ∃ (pos : 0 < B) (w : Fin S → Fin a → Q), Injective w ∧ Injective (extended M w m pos) ∧
      (∀ p r, p ≠ r →
        4*h*(univ.filter fun j => extended M w m pos p j = extended M w m pos r j).card ≤ m) ∧
      (∀ f : Fin m → Q → D, ∀ J : Finset (Fin m), J.card = t → ∀ u : ↥J → D,
        Fintype.card D ^ t * count (project J (fun p j => X p.1 j + f j (extended M w m pos p j))) u =
          S * Fintype.card Q ^ k) := by
  have high : h^64 ≤ Fintype.card Q := by
    rw [hq]
    refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) h) 64).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) big
  obtain ⟨pos,_,half,_⟩ := period_sizes T b ht hh hb hm hbT ha hB hl
  have cap : S ≤ Fintype.card Q ^ a := by rw [ha]; exact label_capacity T b hb hq hs
  exact ⟨pos,label e cap,transfer_explicit e X ht hh hB hl high hk pos (by omega) cap hu⟩

end StocTag119
#print axioms StocTag119.label_injective
#print axioms StocTag119.transfer_explicit
#print axioms StocTag119.tag_core
#check StocTag119.tags_matrix
#check StocTag119.transfer_explicit
#check StocTag119.tag_core

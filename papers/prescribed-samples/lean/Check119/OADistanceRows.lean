import Check119.OADistanceSelect

open Finset OAUniform119
namespace OADistance119
variable {I U Z Q D R : Type} [Fintype I] [DecidableEq I]
  [DecidableEq Q] [DecidableEq D] [AddCommGroup D]
  (code : U → I → Q) (b : I → Q) (mask : Z → I → D) (F : Z → R → D)
  (slot : U → I → R)

def dist (x y : I → D) : ℕ := (univ.filter fun i => x i ≠ y i).card

def Far {A : Type} (r : A → I → D) := ∀ a a', a ≠ a' →
    Fintype.card I / 32 < dist (r a) (r a')

def Separated (t : ℕ) : Prop :=
  (∀ u, (univ.filter (fun i => code u i = b i)).card ≤ 8*t) ∧
  ∀ u v, u ≠ v → (univ.filter (fun i => code u i = code v i)).card ≤ 8*t

def MaskDistance (t : ℕ) : Prop :=
  ∀ z z', z ≠ z' → 16*t*(Fintype.card I / (128*t)) < dist (mask z) (mask z')

theorem one_word (φ : I → Q → D) {t : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t) (u : U) (z z' : Z) (ne : z ≠ z') :
    Fintype.card I / 32 < dist (row code b mask F slot φ u z) (row code b mask F slot φ u z') := by
  have sub : (univ.filter fun i => mask z i ≠ mask z' i) ⊆
      (univ.filter fun i => row code b mask F slot φ u z i ≠ row code b mask F slot φ u z' i) ∪
      (univ.filter fun i => code u i = b i) := by
    classical
    intro i hi
    by_cases h : code u i = b i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by
        simpa [row,h] using (mem_filter.mp hi).2⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have a := hc.1 u
  have c := hz z z' ne
  have p := periods _ _ ht hm
  unfold dist at *
  omega

def eligible (u v : U) : Finset I :=
  univ.filter fun i => code u i ≠ b i ∧ code v i ≠ b i ∧ code u i ≠ code v i

theorem eligible_size {t : ℕ} (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (u v : U) (hne : u ≠ v) :
    29*Fintype.card I ≤ 32*(eligible code b u v).card := by
  let E := fun u => univ.filter fun i => code u i = b i
  let A := univ.filter fun i => code u i = code v i
  have sub : univ ⊆ eligible code b u v ∪ (E u ∪ E v ∪ A) := by
    intro i _
    simp only [eligible,E,A,mem_union,mem_filter,mem_univ,true_and]
    by_cases h : code u i = b i
    · exact Or.inr (Or.inl (Or.inl h))
    by_cases h' : code v i = b i
    · exact Or.inr (Or.inl (Or.inr h'))
    by_cases he : code u i = code v i
    · exact Or.inr (Or.inr he)
    exact Or.inl ⟨h,h',he⟩
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at bound
  have he := card_union_le (E u) (E v)
  have ha := card_union_le (E u ∪ E v) A
  have a : (E u).card ≤ 8*t := hc.1 u
  have c : (E v).card ≤ 8*t := hc.1 v
  have d : A.card ≤ 8*t := hc.2 u v hne
  omega

variable {M : I → Type} (label : ∀ i,M i → Q → D)
abbrev Pair (U Z : Type) := (U × Z) × (U × Z)

abbrev eqAt (p : Pair U Z) (i : I) (x : M i) : Prop :=
  mask p.1.2 i + label i x (code p.1.1 i) = mask p.2.2 i + label i x (code p.2.1 i)

def score (p : Pair U Z) (φ : ∀ i,M i) : ℕ :=
  witnesses (eqAt code mask label p) (eligible code b p.1.1 p.2.1) φ

def output (φ : ∀ i,M i) (p : U × Z) :=
  row code b mask F slot (fun i => label i (φ i)) p.1 p.2

theorem diff_word {t : ℕ} (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (p : Pair U Z) (ne : p.1.1 ≠ p.2.1) (φ : ∀ i,M i)
    (h : dist (output code b mask F slot label φ p.1) (output code b mask F slot label φ p.2)
      ≤ Fintype.card I/32) : 1 ≤ score code b mask label p φ := by
  apply witnesses_positive _ _ _ (eligible_size code b hm hc _ _ ne)
  apply le_trans _ h
  apply card_le_card
  intro i hi
  obtain ⟨hmem,hne⟩ := mem_filter.mp hi
  obtain ⟨a,c,_⟩ := (mem_filter.mp hmem).2
  exact mem_filter.mpr ⟨mem_univ _,by simpa [eqAt,output,row,a,c] using hne⟩

variable [∀ i,Fintype (M i)] [Fintype Q] [Fintype D] [Fintype U] [Fintype Z]
  [DecidableEq U]

def pairs (U Z : Type) [Fintype U] [Fintype Z] [DecidableEq U] :=
  (univ : Finset (Pair U Z)).filter (fun p => p.1.1 ≠ p.2.1)

def cost (φ : ∀ i,M i) : ℕ := ∑ p ∈ pairs U Z, score code b mask label p φ

def CollisionBound : Prop :=
  ∀ i x y, x ≠ b i → y ≠ b i → x ≠ y → ∀ a c : D,
    (univ.filter (fun u : M i => a + label i u x = c + label i u y)).card *
      Fintype.card D * (Fintype.card Q - 2) ≤ Fintype.card (M i) * (Fintype.card Q - 1)

theorem expected_lt_one [∀ i,Nonempty (M i)] {t : ℕ}
    (hm : 256*t ≤ Fintype.card I) (hc : Separated code b t)
    (hq : 16 < Fintype.card Q) (hn : 2 ≤ Fintype.card D)
    (bound : CollisionBound b label)
    (cut : (Fintype.card (U × Z))^32 < (Fintype.card D)^(7*Fintype.card I)) :
    ∑ φ, cost code b mask label φ < Fintype.card (∀ i,M i) := by
  unfold cost
  rw [sum_comm]
  apply total_bound _ _ _ _ _ _ Fintype.card_pos _ cut
  · intro p hp
    have hJ := eligible_size code b hm hc _ _ (mem_filter.mp hp).2
    apply witnesses_bound _ _ _ hn hJ
    intro i hi
    obtain ⟨a,c,e⟩ := (mem_filter.mp hi).2
    exact slot_bound _ _ _ _ hq hn (bound i _ _ a c e _ _)
  · simpa only [Pair,Fintype.card_prod,pow_two] using card_le_univ (pairs U Z)

omit [Fintype Q] [Fintype D] [∀ i,Fintype (M i)] in
theorem far_of_zero {t : ℕ} (ht : 1 ≤ t) (hm : 256*t ≤ Fintype.card I)
    (hc : Separated code b t) (hz : MaskDistance mask t)
    (φ : ∀ i,M i) (h : cost code b mask label φ = 0) :
    Far (output code b mask F slot label φ) := by
  rintro ⟨u,z⟩ ⟨v,z'⟩ hne
  by_cases huv : u = v
  · subst v
    exact one_word code b mask F slot _ ht hm hc hz u z z'
      (fun he => hne (by rw [he]))
  by_contra! close
  have hp : ((u,z),(v,z')) ∈ pairs U Z := mem_filter.mpr ⟨mem_univ _,huv⟩
  have low := diff_word code b mask F slot label hm hc ((u,z),(v,z')) huv φ close
  have up : score code b mask label ((u,z),(v,z')) φ ≤ cost code b mask label φ :=
    single_le_sum (f := fun p => score code b mask label p φ) (fun _ _ => Nat.zero_le _) hp
  omega

end OADistance119
#print axioms OADistance119.one_word
#print axioms OADistance119.diff_word
#print axioms OADistance119.expected_lt_one
#print axioms OADistance119.far_of_zero

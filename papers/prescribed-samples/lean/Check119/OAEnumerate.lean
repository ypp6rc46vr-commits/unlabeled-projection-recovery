import Check119.OARankArray
import Check119.OARankDPMatrix
namespace OAEnumerate119
open OARankStep119 OARankDP119 Finset Function

def family (m k : ℕ) : List (Subsets m k) :=
  ((List.sublistsLen k (List.finRange m)).attach.map (fun z =>
    (⟨z.val.toFinset,by
      obtain ⟨a,b⟩ := List.mem_sublistsLen.mp z.property
      exact mem_powersetCard.mpr ⟨subset_univ _,
        (List.toFinset_card_of_nodup ((List.nodup_finRange m).sublist a)).trans b⟩⟩ :
      Subsets m k))).dedup

theorem family_complete (m k : ℕ) : Complete (family m k) := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro a
  let w := (List.finRange m).filter fun i => decide (i ∈ a.val)
  have e : w.toFinset = a.val := by ext i; simp [w]
  have mem : w ∈ List.sublistsLen k (List.finRange m) := by
    have p : w.Nodup := (List.nodup_finRange m).filter _
    exact List.mem_sublistsLen.mpr ⟨List.filter_sublist,(List.toFinset_card_of_nodup p).symm.trans
      (by rw [e]; exact (mem_powersetCard.mp a.property).2)⟩
  unfold family
  rw [List.mem_dedup]
  exact List.mem_map.mpr ⟨⟨w,mem⟩,List.mem_attach _ _,Subtype.ext e⟩

def tests (m k l : ℕ) : List (Subsets m k ⊕ Subsets m l) :=
  ((family m k).map Sum.inl ++ (family m l).map Sum.inr).dedup

theorem tests_complete (m k l : ℕ) : Complete (tests m k l) := by
  refine ⟨List.nodup_dedup _,?_⟩
  rintro (a|b) <;> simp [tests,(family_complete _ _).2]

theorem tests_length (m k l : ℕ) : (tests m k l).length = m.choose k + m.choose l := by
  obtain ⟨nd,h⟩ := tests_complete m k l
  have e : (tests m k l).toFinset = univ := by ext; simp [h]
  rw [← List.toFinset_card_of_nodup nd,e,card_univ,Fintype.card_sum,subset_count,subset_count]

def computableOuterCols {m t : ℕ} : Outer m t → Fin m → Bool :=
  Sum.elim (fun a i => decide (i ∈ a.val)) (fun a i => decide (i ∈ a.val))

def computableSeedCols {t : ℕ} : Seed t → Fin (128*t+8*t) → Bool :=
  Sum.elim (fun a i => Sum.elim (fun j => decide (j ∈ a.val)) (fun _ => true)
    (finSumFinEquiv.symm i))
    (fun a i => Sum.elim (fun j => decide (j ∈ a.val)) (fun _ => false)
    (finSumFinEquiv.symm i))

theorem outer_eq (m t : ℕ) : computableOuterCols (m:=m) (t:=t) = outerCols := by
  funext a i
  cases a <;> simp [computableOuterCols,outerCols,mark]

theorem seed_eq (t : ℕ) : computableSeedCols (t:=t) = seedCols := by
  funext a i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases a <;> cases j <;>
    simp [computableSeedCols,seedCols,mark,Set.mem_range,small,large,OAUniform119.joint,
      Sum.exists]
  · intro x e
    have := congrArg Fin.val e
    simp at this
    omega
  · intro x _ e
    have := congrArg Fin.val e
    simp at this
    omega

variable {Q : Type} [Fintype Q] (e : Q ≃ Fin (Fintype.card Q))

def vectors (n : ℕ) : List (Fin n → Q) :=
  (List.finRange (Fintype.card Q ^ n)).map
    (((Equiv.refl (Fin n)).arrowCongr e).trans finFunctionFinEquiv).symm

theorem vectors_mem (n : ℕ) (c : Fin n → Q) : c ∈ vectors e n := by
  let a := ((Equiv.refl (Fin n)).arrowCongr e).trans finFunctionFinEquiv
  exact List.mem_map.mpr ⟨a c,List.mem_finRange _,a.symm_apply_apply _⟩

theorem vectors_len (n : ℕ) : (vectors e n).length = Fintype.card Q^n := by simp [vectors]

variable [Field Q] [DecidableEq Q]

def outerData (m t : ℕ) : Fin m → Fin (4*t) → Q :=
  matrix (outerRows (m:=m) (t:=t)) outerGoal (tests m t (8*t)) 0 (vectors e (4*t)) m
    computableOuterCols

def seedData (t : ℕ) : Fin (128*t+8*t) → Fin (18*t) → Q :=
  matrix (fun _ : Seed t => Embedding.refl (Fin (18*t))) seedGoal
    (tests (128*t) t (112*t)) 0 (vectors e (18*t)) _ computableSeedCols

end OAEnumerate119
#print axioms OAEnumerate119.family_complete
#print axioms OAEnumerate119.tests_complete
#print axioms OAEnumerate119.tests_length
#print axioms OAEnumerate119.outer_eq
#print axioms OAEnumerate119.seed_eq
#print axioms OAEnumerate119.vectors_mem
#print axioms OAEnumerate119.vectors_len

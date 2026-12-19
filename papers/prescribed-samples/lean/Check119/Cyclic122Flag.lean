import Check119.Cyclic122Generic
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule
open scoped Classical
variable {I : Type}
abbrev Col (I : Type) := ℕ × (I → Pol)
def lead (c : Col I) : I → ℝ := fun i => (c.2 i).coeff c.1
def Bound (x : I → Pol) (d : ℕ) := ∀ i,(x i).natDegree ≤ d
def pool (M : Submodule Pol (I → Pol)) (d : ℕ) : Set (Col I) :=
  {c | c.1 ≤ d ∧ c.2 ∈ M ∧ Bound c.2 c.1}
def floorSet (B : Set (Col I)) (k : ℕ) := {c ∈ B | c.1 ≤ k}

theorem flag (M : Submodule Pol (I → Pol)) (d : ℕ) :
    ∃ B ⊆ pool M d,LinearIndepOn ℝ lead B ∧
      ∀ k ≤ d,lead '' pool M k ⊆ span ℝ (lead '' floorSet B k) := by
  induction d with
  | zero =>
    obtain ⟨B,b,_,z,l⟩ := exists_linearIndepOn_extension
      (v:=lead) (linearIndepOn_empty ℝ _) (Set.empty_subset (pool M 0))
    refine ⟨B,b,l,fun k hk => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact z.trans (span_mono (Set.image_mono (fun _ h => ⟨h,(b h).1⟩)))
  | succ d ih =>
    obtain ⟨B,b,l,z⟩ := ih
    obtain ⟨C,c,h,s,a⟩ := exists_linearIndepOn_extension l
      (show B ⊆ pool M (d+1) from fun _ f => ⟨Nat.le_succ_of_le (b f).1,(b f).2⟩)
    refine ⟨C,c,a,fun k hk => ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl|lt
    · exact s.trans (span_mono (Set.image_mono (fun _ f => ⟨f,(c f).1⟩)))
    exact (z _ (Nat.le_of_lt_succ lt)).trans
      (span_mono (Set.image_mono (fun _ f => ⟨h f.1,f.2⟩)))

def lifts (B : Set (Col I)) (d : ℕ) : Set (I → Pol) :=
  {x | ∃ c ∈ B,∃ k : ℕ,k+c.1 ≤ d ∧ x = (X : Pol)^k • c.2}

theorem flag_span {M : Submodule Pol (I → Pol)} {d : ℕ} {B : Set (Col I)}
    (b : B ⊆ pool M d)
    (h : ∀ k ≤ d,lead '' pool M k ⊆ span ℝ (lead '' floorSet B k))
    (x : I → Pol) (m : x ∈ M) (u : Bound x d) :
    x ∈ span ℝ (lifts B d) := by
  let L := span ℝ (lifts B d)
  let rec aux (n : ℕ) (hn : n ≤ d) (x : I → Pol) (m : x ∈ M) (u : Bound x n) : x ∈ L := by
    have z := h n hn (Set.mem_image_of_mem lead
      (show (n,x) ∈ pool M n from ⟨le_rfl,m,u⟩))
    have lemma1 (a : I → ℝ) (ha : a ∈ span ℝ (lead '' floorSet B n)) :
        ∃ y : I → Pol,y ∈ M ∧ y ∈ L ∧ Bound y n ∧ ∀ i,(y i).coeff n=a i := by
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨c,⟨e,w⟩,rfl⟩ := ha
        refine ⟨(X : Pol)^(n-c.1) • c.2,M.smul_mem _ (b e).2.1,
          subset_span ⟨c,e,n-c.1,by omega,rfl⟩,fun i => ?_,fun i => ?_⟩
        · change (_ * c.2 i).natDegree ≤ n
          apply (natDegree_mul_le ..).trans
          rw [natDegree_X_pow]
          have t := (b e).2.2 i
          omega
        change (X^(n-c.1) * c.2 i).coeff n = _
        exact (congrArg (Polynomial.coeff (X^(n-c.1)*c.2 i))
          (show n=c.1+(n-c.1) by omega)).trans (coeff_X_pow_mul ..)
      | zero => exact ⟨0,M.zero_mem,L.zero_mem,by simp [Bound],by simp⟩
      | add a b _ _ t r =>
        obtain ⟨p,e,f,g,v⟩ := t
        obtain ⟨q,t,r,s,k⟩ := r
        exact ⟨p+q,M.add_mem e t,L.add_mem f r,fun i =>
          natDegree_add_le_of_degree_le (g i) (s i),by simp [v,k]⟩
      | smul a v _ t =>
        obtain ⟨p,e,f,g,w⟩ := t
        exact ⟨a • p,(M.restrictScalars ℝ).smul_mem _ e,L.smul_mem _ f,
          fun i => (natDegree_smul_le ..).trans (g i),by simp [w]⟩
    obtain ⟨y,e,f,g,w⟩ := lemma1 _ z
    have drop (i) (k) (p : n ≤ k) : (x i-y i).coeff k=0 := by
      rw [coeff_sub]
      rcases Nat.eq_or_lt_of_le p with rfl|lt
      · exact sub_eq_zero.mpr (w i).symm
      rw [coeff_eq_zero_of_natDegree_lt ((u i).trans_lt lt),
        coeff_eq_zero_of_natDegree_lt ((g i).trans_lt lt),sub_zero]
    cases n with
    | zero =>
      have eq : x=y := by
        apply sub_eq_zero.mp
        ext i k
        exact (drop i k (Nat.zero_le _)).trans (coeff_zero _).symm
      rwa [eq]
    | succ n =>
      have lower : Bound (x-y) n :=
        fun i => natDegree_le_iff_coeff_eq_zero.mpr fun k a => drop i k a
      rw [←sub_add_cancel x y]
      exact L.add_mem (aux n (by omega) _ (M.sub_mem m e) lower) f
  termination_by n
  exact aux d le_rfl x m u
end Cyclic122
#print axioms Cyclic122.flag
#print axioms Cyclic122.flag_span

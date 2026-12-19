import Check119.Cyclic122Critical
noncomputable section
namespace Cyclic122
open Finset
open scoped Classical
def locus (P : Finset Node → Prop) (S : Finset ℝ) := ∃ T,P T ∧ atFinite T=S
def ExactDimension (P : Finset Node → Prop) (d : ℕ) :=
  Projects (locus P) d ∧ Independent (locus P) d ∧
    (∀ n,Projects (locus P) n → n ≤ d) ∧ (∀ n,Independent (locus P) n → n ≤ d)

@[simp] theorem atFinite_affine (S : Finset ℝ) : atFinite (Affine S)=S := by
  ext x;simp [Affine]
@[simp] theorem affine_card (S : Finset ℝ) : (Affine S).card=S.card :=
  card_image_of_injective _ (Option.some_injective _)

theorem exact_of {d : ℕ} {P : Finset Node → Prop}
    (lo : ∀ S : Finset ℝ,S.card=d → ∃ T : Finset ℝ,P (Affine T) ∧ S ⊆ T)
    (hi : ∀ (T : Finset Node) (G : Finset ℝ),Free ⊤ G → G ⊆ atFinite T → P T → G.card ≤ d) :
    ExactDimension P d := by
  have a : Projects (locus P) d := by
    apply projects
    intro S m
    obtain ⟨T,t,g⟩ := lo S m
    exact ⟨T,⟨Affine T,t,atFinite_affine T⟩,g⟩
  have b (n) (e : Independent (locus P) n) : n ≤ d := by
    obtain ⟨x,hx,_,⟨T,t,rfl⟩,u⟩ := e
    have z := hi _ _ (free_of_independent hx) u t
    rwa [nodes,card_image_of_injective _ hx.injective,card_univ,Fintype.card_fin] at z
  exact ⟨a,independent a,fun n h => b n (independent h),b⟩

theorem full_dimension {D m : ℕ} (hd : 2 ≤ D) (l : 3*D+1 ≤ m) (h : m ≤ 4*D) :
    ExactDimension (fun T => T.card=m ∧ ¬Works D T) (2*D+2) := by
  apply exact_of
  · intro S s
    obtain ⟨T,⟨t,g⟩,i⟩ := extend_bad hd (m:=m) (by omega) h s
    exact ⟨T,⟨(affine_card T).trans t,g⟩,i⟩
  rintro T G f g ⟨t,b⟩
  exact projective_rank hd (l.trans_eq t.symm) f g b

def Unavoidable (D k : ℕ) (T : Finset Node) := T.card=cutoff D k ∧
    ∀ S : Finset Node,S.card ≤ 3*D+k-cutoff D k → ¬ Works D (T ∪ S)

theorem unavoidable_generic {D k : ℕ} (h : k < D) {T : Finset Node}
    (b : Unavoidable D k T) : CriticalBad D k T := by
  let n := 3*D+k-cutoff D k
  obtain ⟨y,e⟩ := (ae_generic (atFinite T) (Fin n)).exists
  have l : cutoff D k ≤ 3*D+k := by rw [cutoff,if_neg h.ne,lim];omega
  refine ⟨b.1,n,by rw [b.1];exact Nat.add_sub_of_le l,y,e,b.2 _ ?_⟩
  rw [affine_card,nodes,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]

theorem preset_dimension {D k : ℕ} (hd : 2 ≤ D) (hk : 1 ≤ k) (h : k < D) :
    ExactDimension (Unavoidable D k) (2*lim D k+1) ∧
    ExactDimension (CriticalBad D k) (2*lim D k+1) := by
  have lo (S : Finset ℝ) (c : S.card=2*lim D k+1) :
      ∃ T : Finset ℝ,Unavoidable D k (Affine T) ∧ S ⊆ T := by
    obtain ⟨T,b,_,t⟩ := extend_forced hd hk h c
    exact ⟨T,⟨(affine_card _).trans b.1,b.2⟩,t⟩
  refine ⟨exact_of lo (fun _ _ f g b => critical_upper hd hk h f g (unavoidable_generic h b)),
    exact_of ?_ (fun _ _ f g b => critical_upper hd hk h f g b)⟩
  intro S c
  obtain ⟨T,b,t⟩ := lo S c
  exact ⟨T,unavoidable_generic h b,t⟩
end Cyclic122
#print axioms Cyclic122.exact_of
#print axioms Cyclic122.full_dimension
#print axioms Cyclic122.unavoidable_generic
#print axioms Cyclic122.preset_dimension

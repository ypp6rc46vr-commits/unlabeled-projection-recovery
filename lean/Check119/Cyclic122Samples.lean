import Check119.Cyclic122Wronskian
noncomputable section
namespace Cyclic122
open Polynomial Module Finset M122Jac
open scoped Classical
variable {A : Family} {T G S : Finset ℝ} {l : ℕ} {p q : Pol}

def Free (A : Family) (G : Finset ℝ) :=
  ∀ f : ℝ → ℝ, ∃ b : A,∀ x ∈ G,b.val x = f x
def Preset (A : Family) (T G : Finset ℝ) :=
  G ⊆ T ∧ Free A G ∧ ∀ x ∈ T, x ∉ G → ∀ b : A, b.val x=0

theorem restrict (h : Preset A T G) (s : S ⊆ T) : Preset A S (G ∩ S) := by
  refine ⟨inter_subset_right,fun f => ?_,fun x hx hx' => h.2.2 x (s hx)
    (fun g => hx' (mem_inter.mpr ⟨g,hx⟩))⟩
  obtain ⟨b,k⟩ := h.2.1 f
  exact ⟨b,fun y hy => k y (mem_inter.mp hy).1⟩

theorem roots_bound (hp : p ≠ 0) (z : ∀ x ∈ T,eval x p = 0) : T.card ≤ p.natDegree := by
  have sub : T ⊆ p.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (z x hx))
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

theorem samples (T : Finset ℝ) (n : ℕ) :
    ∃ Q : Finset ℝ,Disjoint T Q ∧ Q.card=n := by
  obtain ⟨Q,h,k⟩ := (T.finite_toSet.infinite_compl).exists_subset_card_eq n
  exact ⟨Q,disjoint_left.mpr (fun _ ht hq => h hq ht),k⟩

def report (A : Family) (G : Finset ℝ) : A →ₗ[ℝ] ↥G → ℝ :=
  (effects (fun x : ↥G => x.val)).domRestrict A

theorem sample_bound (map : A →ₗ[ℝ] Pol) (d : ℕ)
    (dg : ∀ b,(map b).natDegree ≤ d) (sub : S ⊆ T) (live : S.Nonempty) (free : Free A S)
    (z : ∀ b,∀ x ∈ T \ S,eval x (map b)=0)
    (kill : ∀ b,map b = 0 → ∀ x ∈ S,b.val x = 0) : T.card ≤ d+1 := by
  obtain ⟨Q,hQ,sQ⟩ := samples (T \ S) (d+1-(T \ S).card)
  let f : A →ₗ[ℝ] ↥Q → ℝ := LinearMap.pi fun x => (leval x.val).comp map
  have surj : Function.Surjective (report A S) := by
    intro g
    obtain ⟨b,hb⟩ := free (fun x => if h : x ∈ S then g ⟨x,h⟩ else 0)
    exact ⟨b,funext fun x => (hb x x.property).trans (dif_pos x.property)⟩
  have inject (b) (zero : f b = 0) : report A S b = 0 := by
    have eq : map b = 0 := by
      by_contra bad
      have e : ((T \ S) ∪ Q).card ≤ d := by
        refine le_trans (roots_bound bad ?_) (dg b)
        intro x hx
        rcases mem_union.mp hx with w|w
        · exact z b x w
        exact congrFun zero ⟨x,w⟩
      rw [card_union_of_disjoint hQ,sQ] at e
      omega
    exact funext fun x => kill b eq x x.property
  have e := Slope50.bound (report A S) f surj inject
  rw [finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_coe,sQ,card_sdiff_of_subset sub] at e
  have k := card_pos.mpr live
  omega
end Cyclic122
#print axioms Cyclic122.roots_bound
#print axioms Cyclic122.sample_bound

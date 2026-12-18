import Check119.AxisFive53Joint
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000
namespace AxisFive53
open Seven53 P50 P50Perm Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6} {g h l : Perm 6}

theorem missing (c : Case v X Y σ) {S : Finset I}
    (a x b y : Fin 7) (big : 2*(d-1)<S.card) : ∃ i ∈ S, σ i a≠x ∧ σ i b≠y := by
  by_contra! n
  let A := univ.filter fun i => σ i a=x
  let B := univ.filter fun i => σ i b=y
  have sub : S ⊆ A ∪ B := by
    intro i hi
    by_cases e : σ i a=x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,n i hi e⟩)
  have q := (card_le_card sub).trans (card_union_le A B)
  have : A.card ≤ d-1 := c.edge _ _
  have : B.card ≤ d-1 := c.edge _ _
  omega

omit [Fintype I] in
theorem liftDim {S : Finset I} {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (ch : count (L g ⊓ L (σ i))=3) (cq : count (L g ⊓ L (σ j))=3)
    {k : Fin 7} (out : idx (g⁻¹*σ i) ((g⁻¹*σ j) k) ≠ idx (g⁻¹*σ i) k) :
    4 ≤ count (L g ⊓ L (σ i) ⊔ L g ⊓ L (σ j)) ∧
    (L g ⊓ L (σ i) ⊔ L g ⊓ L (σ j)) ≤ pool g σ S := by
  have sub : ¬ L g ⊓ L (σ i) ≤ L g ⊓ L (σ j) := by
    intro le
    exact out (identify fun x hx => constant (le hx) (idx_apply _ _))
  constructor
  · by_cases q : L g ⊓ L (σ j) ≤ L g ⊓ L (σ i)
    · exact (sub (eq_of_le_of_finrank_eq q (cq.trans ch.symm)).ge).elim
    have h : (L g ⊓ L (σ i) : Seven53.Sub) < L g ⊓ L (σ i) ⊔ L g ⊓ L (σ j) :=
      lt_iff_le_not_ge.mpr ⟨le_sup_left,fun e => q (le_sup_right.trans e)⟩
    have : count (L g ⊓ L (σ i)) < count (L g ⊓ L (σ i) ⊔ L g ⊓ L (σ j)) :=
      Submodule.finrank_lt_finrank_of_lt h
    omega
  exact sup_le (Finset.le_sup (f:=fun k => L g ⊓ L (σ k)) hi)
    (Finset.le_sup (f:=fun k => L g ⊓ L (σ k)) hj)

theorem exclude (c : Case v X Y σ) (r : dim X Y=5) (a : rank X Y g=1) : False := by
  obtain ⟨x,y⟩ := lower c g (fun i b => highUnique c r.ge b a)
  let S := free X Y g σ
  let F := pool g σ S
  have cap := c.cap g
  rw [r,a,show price 6 6 5 1=15 by decide] at cap
  have hd := c.hd
  have lb : d-1 < S.card := by unfold S;omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
  have rows (j) (hj : j ∈ S) := row c r a hj
  obtain ⟨sep,ch,_⟩ := rows i hi
  obtain ⟨A,B,t,_,_,_,all,ca,cb,ct⟩ := blocks sep ch
  obtain ⟨u,ua⟩ := idx_surj (g⁻¹*σ i) A
  obtain ⟨w,wb⟩ := idx_surj (g⁻¹*σ i) B
  have dim : 4 ≤ count F := by
    obtain ⟨j,hj,e⟩ : ∃ j ∈ S, σ j u≠σ i u := by
      by_contra! n
      have sub : S ⊆ univ.filter (fun j => σ j u=σ i u) :=
        fun j hj => mem_filter.mpr ⟨mem_univ _,n j hj⟩
      exact (not_le.mpr lb ((card_le_card sub).trans (c.edge _ _))).elim
    obtain ⟨dis,cj,_⟩ := rows j hj
    have out := insideBlock sep ca ua dis e
    have inc := liftDim hi hj ch cj (k:=u) (by rw [ua];exact out)
    exact inc.1.trans (mono inc.2)
  obtain ⟨upper,q⟩ := paid c r a ⟨i,hi⟩
  change count F ≤ 5 at upper
  change _ < _ + ((6-count F)+2*(5-count F)) at q
  change 3*(3*d) ≤ _ + S.card at y
  have eq : count F=4 := by omega
  have big : 2*(d-1) < S.card := by omega
  obtain ⟨j,hj,e,e'⟩ := missing c u (σ i u) w (σ i w) big
  obtain ⟨dis,cj,_⟩ := rows j hj
  have out := insideBlock sep ca ua dis e
  have out' := insideBlock sep cb wb dis e'
  obtain ⟨lo,le⟩ := liftDim hi hj ch cj (k:=u) (by rw [ua];exact out)
  have up := (mono le).trans eq.le
  have sum : L g ⊓ L (σ i) ⊔ L g ⊓ L (σ j) = F :=
    eq_of_le_of_finrank_eq le ((le_antisymm up lo).trans eq.symm)
  obtain ⟨z,zt⟩ := idx_surj (g⁻¹*σ i) t
  let T := block (g⁻¹*σ i) t
  have zmem : z ∈ T := memB.mpr zt
  have use (k) (hk : k ∈ S) : (g⁻¹*σ k) z ∈ T.erase z := by
    obtain ⟨ns,dk,_⟩ := rows k hk
    let p := g⁻¹*σ k
    have sub : T ⊆ block p (idx p z) := by
      intro b hb
      apply memB.mpr
      apply identify
      intro x hx
      have inc : L g ⊓ L (σ k) ≤ F := Finset.le_sup (f:=fun i => L g ⊓ L (σ i)) hk
      have h := inc hx
      rw [←sum] at h
      obtain ⟨s,hs,v,hv,rfl⟩ := mem_sup.mp h
      have ez := escape dis cj ch all ct ua wb out out' up (memB.mp hb) zt
      exact congrArg₂ (· + ·) (constant hs ((memB.mp hb).trans zt.symm)) (constant hv ez)
    have rev := (Finset.eq_of_subset_of_card_le sub ((atMost ns dk _).trans ct.ge)).symm
    apply mem_erase.mpr
    refine ⟨moved ns z,?_⟩
    rw [←rev]
    exact memB.mpr (idx_apply _ _)
  obtain ⟨b,b',_,bt⟩ := card_eq_two.mp (show (T.erase z).card=2 by
    rw [card_erase_of_mem zmem];unfold T;omega)
  obtain ⟨k,hk,u,v⟩ := missing c z (g b) z (g b') big
  have e := use k hk
  rw [bt,mem_insert,mem_singleton] at e
  rcases e with e|e
  · exact u (by simpa using congrArg g e)
  exact v (by simpa using congrArg g e)

end
end AxisFive53
#print axioms AxisFive53.missing
#print axioms AxisFive53.liftDim
#print axioms AxisFive53.exclude
namespace Seven53.Case
open P50
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6} {g : Perm 6}

theorem axisFive (c : Case v X Y σ) (r : dim X Y=5) (a : rank X Y g=1) : False :=
  AxisFive53.exclude c r a
end Seven53.Case
#print axioms Seven53.Case.axisFive

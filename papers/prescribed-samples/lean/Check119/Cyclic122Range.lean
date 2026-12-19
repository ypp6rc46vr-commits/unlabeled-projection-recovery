import Check119.Cyclic122Strip
noncomputable section
namespace Cyclic122
open Polynomial Finset
open scoped Classical
variable {A : Family} {H T G : Finset ℝ} {l s D k : ℕ} {p q u v : Pol}

theorem classify (preset : Preset A T G) (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l)
    (nz : four p q ≠ 0) (z : ∀ x ∈ T,eval x (four p q)=0) :
    (T.card ≤ 2*l+1 ∧ 1 ≤ l) ∨ (∀ x ∈ G,eval x p=0 ∧ eval x q=0) := by
  by_cases m : ∀ x ∈ G,eval x p=0 ∧ eval x q=0
  · exact Or.inr m
  let S := G.filter fun x => ¬(eval x p=0 ∧ eval x q=0)
  push Not at m
  obtain ⟨x,hx,h⟩ := m
  have live : S.Nonempty := ⟨x,mem_filter.mpr ⟨hx,fun e => h e.1 e.2⟩⟩
  have sub : S ⊆ T := (filter_subset ..).trans preset.1
  have pos : 1 ≤ l := by
    have := four_limit dp dq nz z
    have := card_pos.mpr (show T.Nonempty from live.mono sub)
    omega
  refine Or.inl ⟨sample_bound (wrMap p q A) _ (fun b => wr_deg dp dq _) sub live ?_ ?_ ?_,pos⟩
  · intro f
    obtain ⟨b,k⟩ := preset.2.1 f
    exact ⟨b,fun y hy => k y (mem_filter.mp hy).1⟩
  · intro b y hy
    obtain ⟨a,c⟩ := mem_sdiff.mp hy
    by_cases g : y ∈ G
    · have e : eval y p=0 ∧ eval y q=0 := by_contra fun h => c (mem_filter.mpr ⟨g,h⟩)
      change eval y (wr p q b.val)=0
      simp [wr,e.1,e.2]
    exact fixed b.val (z y a) (preset.2.2 y a g b)
  intro b e y hy
  exact move b.val (z y (sub hy)) nz (mem_filter.mp hy).2 e

theorem mixed (b : H ⊆ T) (ds : l+s ≤ D) (small : 1 ≤ s)
    (size : 3*D+k ≤ H.card+(2*s+1)) (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l)
    (nz : four p q ≠ 0) (z : ∀ x ∈ H,eval x (four p q)=0)
    (both : ∀ x ∈ G ∩ H,eval x p=0 ∧ eval x q=0) :
    Certificate D k (T \ G) := by
  let U := H \ G
  have d : Disjoint (G ∩ H) U := disjoint_left.mpr fun _ hg hu =>
    (mem_sdiff.mp hu).2 (mem_inter.mp hg).1
  have r : ∀ x ∈ U,eval x (four p q)=0 := fun x hx => z x (mem_sdiff.mp hx).1
  obtain ⟨j,e,a,t,da,dt,n,w⟩ := strip dp dq nz r d both
  have limU := four_limit da dt n w
  have card : U.card + (G ∩ H).card = H.card := by
    unfold U
    rw [inter_comm]
    exact card_sdiff_add_card_inter _ _
  have lo : D+k-1+2*j ≤ U.card := by omega
  have jl : lim D k ≤ j := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))
  exact ⟨j,jl,by omega,U,sdiff_subset_sdiff b (Finset.Subset.refl G),lo,a,t,da,dt,n,w⟩

theorem range_split (preset : Preset A T G) (hd : 2 ≤ D) (hk : 1 ≤ k) (ds : l+s ≤ D)
    (m : 3*D+k ≤ T.card)
    (dp : p.natDegree ≤ l) (dq : q.natDegree ≤ l) (du : u.natDegree ≤ s) (dv : v.natDegree ≤ s)
    (nz : four p q * four u v ≠ 0) (z : ∀ x ∈ T,eval x (four p q * four u v)=0) :
    T.card+3*G.card ≤ 4*D ∨ Certificate D k (T \ G) := by
  let B := T.filter fun x => eval x (four p q)=0
  let C := T \ B
  have b : B ⊆ T := filter_subset ..
  have c : C ⊆ T := sdiff_subset
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp nz
  have za : ∀ x ∈ B,eval x (four p q)=0 := fun x hx => (mem_filter.mp hx).2
  have zb : ∀ x ∈ C,eval x (four u v)=0 := by
    intro x hx
    obtain ⟨r,k⟩ := mem_sdiff.mp hx
    have w := z x r
    rw [eval_mul] at w
    exact (mul_eq_zero.mp w).resolve_left (fun e => k (mem_filter.mpr ⟨r,e⟩))
  have t : C.card+B.card = T.card := card_sdiff_add_card_eq_card b
  have p1 := restrict preset b
  have p2 := restrict preset c
  rcases classify p1 dp dq na za with ⟨a,f⟩|a <;> rcases classify p2 du dv nb zb with ⟨y,h⟩|y
  · omega
  · exact Or.inr (mixed c (by omega : s+l ≤ D) f (by omega) du dv nb zb y)
  · exact Or.inr (mixed b ds h (by omega) dp dq na za a)
  have eq : G ∩ C = G \ (G ∩ B) := by
    ext x
    simp only [C,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,fun t => h.2.2 t.2⟩,fun h =>
      ⟨h.1,preset.1 h.1,fun k => h.2 ⟨h.1,k⟩⟩⟩
  have g := card_sdiff_add_card_eq_card (show G ∩ B ⊆ G from inter_subset_left)
  rw [←eq] at g
  have z1 := common dp dq na za p1.1 a
  have z2 := common du dv nb zb p2.1 y
  exact Or.inl (by omega)

theorem range_bound (preset : Preset A T G) (hk : 1 ≤ k) (_ku : k ≤ D)
    (m : 3*D+k ≤ T.card) (f : T.card-G.card < cutoff D k)
    (r : T.card+3*G.card ≤ 4*D ∨ Certificate D k (T \ G)) : False := by
  unfold cutoff lim at f
  rcases r with e | ⟨j,h,l,U,b,c,_⟩
  · split at f <;> omega
  have bound := card_le_card b
  rw [card_sdiff_of_subset preset.1] at bound
  unfold lim at h
  split at f <;> omega
end Cyclic122
#print axioms Cyclic122.mixed
#print axioms Cyclic122.range_split
#print axioms Cyclic122.range_bound

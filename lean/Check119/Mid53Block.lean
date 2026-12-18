import Check119.Mid53Cost
import Check119.Mid53Orbit
set_option maxHeartbeats 1300000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem simultaneous (sz : count (L g ⊔ L h ⊔ L j) ≤ 12)
    (le : L l ≤ L g ⊔ L h ⊔ L j) :
    ∃ B : Finset (Fin 7),B.Nonempty ∧ B.card ≤ 3 ∧
      (∀ i ∈ B,h.symm (g i) ∈ B) ∧ (∀ i ∈ B,h.symm (j i) ∈ B) ∧ (∀ i ∈ B,h.symm (l i) ∈ B) := by
  let J := L g ⊓ L h ⊓ L j
  have n : 2 ≤ count J := by
    have e : count (L g ⊔ L h ⊔ L j)+count J=14 := HeptTri52.orth g h j
    omega
  obtain ⟨x,hx,u,v,f⟩ : ∃ x ∈ J,∃ u v,x.1 u ≠ x.1 v := by
    by_contra! same
    have s : J ≤ base := by
      intro y hy
      refine mem_span_singleton.mpr ⟨y.1 0,?_⟩
      apply Prod.ext
      · funext i;simpa [diag] using same y hy 0 i
      funext i
      obtain ⟨i,rfl⟩ := h.surjective i
      rw [←(graph _ _).mp hy.1.2]
      simpa [diag] using same y hy 0 i
    have := (mono s).trans (show count base≤1 from base_dim.le)
    omega
  have xl : x ∈ L l := by
    apply (HeptTri52.test x l).mp
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (le hz)
    obtain ⟨m,hm,p,hp,rfl⟩ := mem_sup.mp ha
    change HeptTri52.duality x (m+p+b)=0
    rw [map_add,map_add]
    change HeptTri52.pair x m+HeptTri52.pair x p+HeptTri52.pair x b=0
    rw [(HeptTri52.test _ g).mpr hx.1.1 _ hm,(HeptTri52.test _ h).mpr hx.1.2 _ hp,
      (HeptTri52.test _ j).mpr hx.2 _ hb,zero_add,zero_add]
  obtain ⟨i,b⟩ := fiber_three x.1 u v f
  let B := univ.filter fun k => x.1 k=x.1 i
  have step (p : Perm 6) (z : x ∈ L p) (k : Fin 7) (hk : k ∈ B) : h.symm (p k) ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [(graph _ _).mp hx.1.2,Equiv.apply_symm_apply,←(graph _ _).mp z]
    exact (mem_filter.mp hk).2
  exact ⟨B,⟨i,by simp [B]⟩,b,step _ hx.1.1,step _ hx.2,step _ xl⟩

def arrow (p : Perm 6) (i : Fin 7) : Dom := (one i,one (p i))
theorem arrow_in (p : Perm 6) (i : Fin 7) : arrow p i ∈ L p := by
  apply (graph p _).mpr
  intro k
  simp [arrow,one,Pi.single_apply]
theorem arrow_ne (off : ∀ i j,X i≠Y j) (p : Perm 6) (i : Fin 7) :
    arrow p i ∉ K X Y := by
  intro m
  have t := LinearMap.mem_ker.mp m.1
  apply off i (p i)
  apply sub_eq_zero.mp
  simpa [T,comb,arrow,one,Pi.single_apply,ite_smul,sub_eq_add_neg] using t

theorem orbit_link (B : Finset (Fin 7)) (b : B.card ≤ 3)
    (step : ∀ i ∈ B,h.symm (j i) ∈ B) (move : ∀ i ∈ B, j i ≠ h i)
    (i : Fin 7) (hi : i ∈ B) (u : h.symm (g i) ∈ B) : arrow g i ∈ L h ⊔ L j := by
  let f : Perm 6 := j.trans h.symm
  let U := L h ⊔ L j
  have edge (k) : (one k-one (f k),(0:Coef 6)) ∈ U := by
    have q := U.sub_mem (mem_sup_right (arrow_in j k)) (mem_sup_left (arrow_in h (f k)))
    simpa [arrow,f] using q
  have s : (one i-one (h.symm (g i)),(0:Coef 6)) ∈ U := by
    have mv : ∀ k ∈ B,f k ≠ k := fun k hk t => move k hk (h.symm_apply_eq.mp t)
    rcases travel B b f step mv i _ hi u with w|w|w
    · rw [←w,sub_self];exact U.zero_mem
    · rw [←w];exact edge i
    rw [←w]
    simpa only [Prod.mk_add_mk,sub_add_sub_cancel,add_zero] using U.add_mem (edge i) (edge (f i))
  have t := U.add_mem s (mem_sup_left (arrow_in h (h.symm (g i))))
  simpa [arrow] using t
end
end Seven53

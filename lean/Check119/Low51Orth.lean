import Check119.Low51Param
namespace Low51
open P50 F51 Module Submodule Finset
variable {g h l : Perm 4}
theorem perp {x z : Dom} (a : x ∈ L g) (b : z ∈ L g) :
    (∑ i,x.1 i*z.1 i) = ∑ i,x.2 i*z.2 i := by
  rw [←Equiv.sum_comp g (fun i => x.2 i*z.2 i)]
  exact sum_congr rfl fun i _ => congrArg₂ (· * ·) ((graph g x).mp a i) ((graph g z).mp b i)

theorem contra_graph (le : L l ≤ L g ⊔ L h) : L g ⊓ L h ≤ L l := by
  intro x hx
  apply (graph _ _).mpr
  intro i
  let z := (F51.one i,F51.one (l i))
  have zl : z ∈ L l := by
    apply (graph _ _).mpr
    intro j
    simp [z,F51.one,Pi.single_apply]
  obtain ⟨u,a,v,b,eq⟩ := mem_sup.mp (le zl)
  have e : (∑ j,x.1 j*z.1 j) = ∑ j,x.2 j*z.2 j := by
    rw [←eq]
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,sum_add_distrib,
      perp hx.1 a,perp hx.2 b]
  simpa [z,F51.one,Pi.single_apply] using e

variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem stays (_c : Config v X Y σ) (sub : K X Y ≤ L g ⊔ L h)
    (le : line X Y l ≤ line X Y g) : L g ⊓ L h ≤ L l := by
  apply contra_graph
  intro z hz
  have w : T X Y z ∈ (L g).map (T X Y) := by
    rw [imageL];apply le;rw [←imageL];exact mem_map_of_mem hz
  obtain ⟨y,b,eq⟩ := w
  have p : z-y ∈ K X Y := ⟨LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self]),
    W.sub_mem (L_le _ hz) (L_le _ b)⟩
  simpa using (L g ⊔ L h).add_mem (sub p) (show y ∈ L g ⊔ L h from (le_sup_left : L g ≤ L g ⊔ L h) b)

theorem outside (c : Config v X Y σ) (r : dim X Y=3)
    (a : rank X Y g=1) (b : rank X Y h=1) (ne : ¬line X Y g ≤ line X Y h)
    (sub : K X Y ≤ L g ⊔ L h) :
    ∃ i,rank X Y (σ i)=2 ∧ ¬L g ⊓ L h ≤ L (σ i) ∧ ¬line X Y g ≤ line X Y (σ i) ∧
      ¬line X Y h ≤ line X Y (σ i) := by
  classical
  by_contra! no
  let D := univ.filter fun i => L g ⊓ L h ≤ L (σ i)
  let F w := univ.filter fun i => line X Y w ≤ line X Y (σ i)
  obtain ⟨_,j,u⟩ := axis_pair c a ne (.inl ⟨r,b⟩)
  have t := thin c D _ j.ge (fun i hi => (mem_filter.mp hi).2)
  have f w := axis_cap c w (F w) (fun i hi => (mem_filter.mp hi).2)
  have lo (i) : 3 ≤ rank X Y (σ i) + (if i ∈ D then 1 else 0) +
      (if i ∈ F g then 1 else 0) + (if i ∈ F h then 1 else 0) := by
    have := c.pos (σ i)
    by_cases p : rank X Y (σ i)=1
    · rcases P50Perm.axes_three c.cx c.off c.middle.1 a b p with e|e|e
      · exact (ne e.le).elim
      · rw [if_pos (show i ∈ D from mem_filter.mpr ⟨mem_univ _,stays c sub e.ge⟩),
          if_pos (show i ∈ F g from mem_filter.mpr ⟨mem_univ _,e.le⟩)]
        omega
      · have k := stays (l:=σ i) c (sub.trans (sup_comm _ _).le) e.ge
        rw [inf_comm] at k
        rw [if_pos (show i ∈ D from mem_filter.mpr ⟨mem_univ _,k⟩),
          if_pos (show i ∈ F h from mem_filter.mpr ⟨mem_univ _,e.le⟩)]
        omega
    by_cases z : rank X Y (σ i)=2
    · by_cases q : L g ⊓ L h ≤ L (σ i)
      · rw [if_pos (show i ∈ D from mem_filter.mpr ⟨mem_univ _,q⟩)];omega
      by_cases y : line X Y g ≤ line X Y (σ i)
      · rw [if_pos (show i ∈ F g from mem_filter.mpr ⟨mem_univ _,y⟩)];omega
      have w : line X Y h ≤ line X Y (σ i) := no i z q y
      rw [if_pos (show i ∈ F h from mem_filter.mpr ⟨mem_univ _,w⟩)]
      omega
    omega
  have v := sum_le_sum (s:=univ) fun i _ => lo i
  simp only [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,sum_ite_mem,univ_inter,mul_one] at v
  rw [r] at u
  have := f g;have := f h;have := c.hd
  omega
end Low51

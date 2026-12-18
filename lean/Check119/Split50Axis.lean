import Check119.Split50Rig
namespace Flag50.Bad
open Ent50 Finset
open scoped Classical
variable {s d : ℕ} {I : Type} {v : I × Fin d → ℝ} {a : Bad v s}
    {g : Finset I} {H : S (P50.Vec d)}

theorem edge (h : a.Rigid g H) :
    ∃ x y,a.points x ≠ a.points y ∧ a.points x - a.points y ∈ H := by
  by_contra! no
  have e : rel a.points H = rel a.points ⊥ := by
    ext i j
    rw [rel_bot]
    constructor
    · intro m
      by_contra ne
      exact no i j ne m
    intro eq
    change a.points i-a.points j ∈ H
    rw [eq,sub_self]; exact H.zero_mem
  have u := h.pos
  unfold f at u
  rw [e,sub_self] at u
  exact lt_irrefl _ u

theorem axis (h : a.Rigid g H) :
    ∃ i ∈ g, ∀ j k,a.points j-a.points k ∈ H → k=j ∨ k=a.flip i j := by
  by_contra! bad
  obtain ⟨x,y,ne,m⟩ := edge h
  let u := a.points x-a.points y
  have pos : u≠0 := sub_ne_zero.mpr ne
  have all : ∀ j,∃ k,a.points j-a.points k=u := by
    refine h.conn (fun j => ∃ k,a.points j-a.points k=u) ⟨x,y,rfl⟩ ?_
    rintro i hi j ⟨k,e⟩
    obtain ⟨b,c,t,w,r⟩ := bad i hi
    have z := (h.rows i hi).resolve_left (fun f => (f b c t).elim w r)
    have q := sub_eq_zero.mpr (z j k (by rw [e];exact m))
    rw [sub_sub_sub_comm,sub_eq_zero] at q
    exact ⟨a.flip i k,q.symm.trans e⟩
  have ex : ∃ l,u l ≠ 0 := by
    by_contra! no
    exact pos (funext no)
  obtain ⟨l,n⟩ := ex
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => a.points j l) ⟨x,mem_univ x⟩
  obtain ⟨j,_,hj⟩ := univ.exists_min_image (fun j => a.points j l) ⟨x,mem_univ x⟩
  obtain ⟨b,eb⟩ := all i
  obtain ⟨c,ec⟩ := all j
  have p := congrFun eb l
  have q := congrFun ec l
  simp only [Pi.sub_apply] at p q
  exact n (by linarith only [p,q,hi b (mem_univ _),hj c (mem_univ _)])

theorem blocks_all (h : a.Rigid g H) :
    ∃ (q : I) (u : P50.Vec d), u ≠ 0 ∧
      ∀ j, a.points (a.flip q j) - a.points j = u ∨ a.points (a.flip q j) - a.points j = -u := by
  obtain ⟨x,y,ne,m⟩ := edge h
  obtain ⟨q,_,pair⟩ := axis h
  let u := a.points y - a.points x
  have nz : u≠0 := sub_ne_zero.mpr ne.symm
  have uH : u ∈ H := by simpa [u] using H.neg_mem m
  let P := fun j => ∃ k,a.points k-a.points j=u ∨ a.points k-a.points j= -u
  have valid (j k) (e : a.points k-a.points j=u ∨ a.points k-a.points j= -u) :
      a.points j-a.points k ∈ H ∧ k ≠ j := by
    rw [← neg_sub]
    rcases e with e|e <;> rw [e]
    · exact ⟨H.neg_mem uH,fun t => nz (by rw [← e,t,sub_self])⟩
    exact ⟨H.neg_mem (H.neg_mem uH),fun t => (neg_ne_zero.mpr nz) (by rw [←e,t,sub_self])⟩
  have all : ∀ j,P j := by
    refine h.conn P ⟨x,y,Or.inl rfl⟩ ?_
    rintro i hi j ⟨k,e⟩
    obtain ⟨jk,diff⟩ := valid j k e
    rcases h.rows i hi with p|p
    · rw [← (p j k jk).resolve_left diff]
      refine ⟨j,?_⟩
      rw [←neg_sub]
      rcases e with t|t <;> simp [t]
    have z := sub_eq_zero.mpr (p j k jk)
    rw [sub_sub_sub_comm,sub_eq_zero] at z
    refine ⟨a.flip i k,?_⟩
    rw [←neg_sub,←z,neg_sub]
    exact e
  refine ⟨q,u,nz,fun j => ?_⟩
  obtain ⟨k,e⟩ := all j
  obtain ⟨jk,diff⟩ := valid j k e
  rw [←(pair j k jk).resolve_left diff]
  exact e
end Flag50.Bad

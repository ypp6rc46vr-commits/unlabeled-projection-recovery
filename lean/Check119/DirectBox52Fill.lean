import Check119.DirectBox52Corner
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


theorem pinUnit (zero : ∀ j,line T j) (ne : ∀ j,o j≠a j)
    (used : a i ∈ vals T i) (lt : light T i (a i))
    (width : ∀ j,j≠i → vals (pin T i (a i)) j={o j,a j}) :
    ∃ c : ℤ,c.natAbs=1 ∧ ∀ x,x i=a i → T x = c*box o a x := by
  obtain ⟨c,eq⟩ := pinMultiple zero ne width
  refine ⟨c,?_,fun x e => by simpa only [pin,e,if_true] using eq x⟩
  have pos : c.natAbs > 0 := by
    apply Int.natAbs_pos.mpr
    intro cz
    obtain ⟨x,nx⟩ := pin_nz used
    exact nx (by rw [eq,cz,zero_mul])
  have m : mass (pin T i (a i)) = c.natAbs * mass (pin (box o a) i (a i)) := by
    simp only [mass,eq,Int.natAbs_mul,mul_sum]
  have l := sliceLower univ (fun j _ => boxLine o a j) (i:=i) (u:=a i)
    (mem_vals.mpr ⟨update o i (a i),by rw [flip ne];decide,update_self _ _ _⟩)
  by_contra bad
  have h := Nat.mul_le_mul (show 2 ≤ c.natAbs by omega) l
  unfold light at lt
  omega

omit [Fintype α] [DecidableEq J] in
theorem away (_ne : ∀ j,o j≠a j) {x : J → α} (h : x i ≠ o i) (k : x i ≠ a i) :
    box o a x=0 := by
  by_contra z
  exact k ((box_value z i).resolve_left h)

theorem fill (zero : ∀ j,line T j) (h : Cover T i o a b) :
    ∃ c d : ℤ,c.natAbs=1 ∧ d.natAbs=1 ∧ ∀ x,T x = c*box o a x + d*box o b x := by
  have na (j) := (h.distinct j).1
  have nb (j) := (h.distinct j).2.1
  have ab := (h.distinct i).2.2
  obtain ⟨c,uc,lc⟩ := pinUnit zero na (by simp [h.ranges]) h.first h.left
  obtain ⟨d,ud,ld⟩ := pinUnit zero nb (by simp [h.ranges]) h.second h.right
  let R x := T x - (c*box o a x + d*box o b x)
  have z : line R i := by
    intro x
    simp only [R,sum_sub_distrib,sum_add_distrib,←mul_sum,zero i x,boxLine o a i x,boxLine o b i x,
      mul_zero,add_zero,sub_zero]
  have only (x) (n : R x ≠ 0) : x i=o i := by
    by_contra bad
    by_cases e : x i=a i
    · have b0 := away nb bad (fun t => ab (e.symm.trans t))
      simp [R,lc x e,b0] at n
    have a0 := away na bad e
    by_cases f : x i=b i
    · simp [R,ld x f,a0] at n
    have b0 := away nb bad f
    have t : T x ≠ 0 := by simpa [R,a0,b0] using n
    have p := val_of t i
    simp [h.ranges,bad,e,f] at p
  refine ⟨c,d,uc,ud,fun x => ?_⟩
  by_contra e
  have n : R x≠0 := sub_ne_zero.mpr e
  obtain ⟨u,ne,m⟩ := next_value z n
  have q := only _ m
  rw [update_self] at q
  exact ne (q.trans (only x n).symm)

end DirectBox52
#print axioms DirectBox52.pinUnit
#print axioms DirectBox52.away
#print axioms DirectBox52.fill

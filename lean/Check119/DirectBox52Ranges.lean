import Check119.DirectBox52Slices
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


omit [Fintype α] in
theorem pairs (A B : Finset α) (da : A.card=2) (db : B.card=2) (d : (A ∪ B).card=3) :
    ∃ o a b : α,o≠a ∧ o≠b ∧ a≠b ∧ A={o,a} ∧ B={o,b} ∧ A ∪ B={o,a,b} := by
  have t := card_union_add_card_inter A B
  obtain ⟨o,e⟩ := card_eq_one.mp (show (A ∩ B).card=1 by omega)
  have m := mem_inter.mp (show o ∈ A ∩ B by simp [e])
  obtain ⟨a,ea⟩ := card_eq_one.mp (show (A.erase o).card=1 by rw [card_erase_of_mem m.1,da])
  obtain ⟨b,eb⟩ := card_eq_one.mp (show (B.erase o).card=1 by rw [card_erase_of_mem m.2,db])
  have ha : a ∈ A.erase o := by simp [ea]
  have hb : b ∈ B.erase o := by simp [eb]
  have na := (mem_erase.mp ha).1.symm
  have nb := (mem_erase.mp hb).1.symm
  have ab : a≠b := by
    intro bad
    have am := mem_inter.mpr ⟨(mem_erase.mp ha).2,show a ∈ B from bad.symm ▸ (mem_erase.mp hb).2⟩
    exact na (mem_singleton.mp (e ▸ am : a ∈ ({o} : Finset α))).symm
  have ma : A={o,a} := by rw [←ea,insert_erase m.1]
  have mb : B={o,b} := by rw [←eb,insert_erase m.2]
  refine ⟨o,a,b,na,nb,ab,ma,mb,?_⟩
  ext u
  simp only [ma,mb,mem_union,mem_insert,mem_singleton]
  tauto

structure Cover (T : (J → α) → ℤ) (i : J) (o a b : J → α) : Prop where
  distinct : ∀ j,o j≠a j ∧ o j≠b j ∧ a j≠b j
  ranges : ∀ j,vals T j={o j,a j,b j}
  first : light T i (a i)
  second : light T i (b i)
  left : ∀ j,j≠i → vals (pin T i (a i)) j={o j,a j}
  right : ∀ j,j≠i → vals (pin T i (b i)) j={o j,b j}

theorem buildCover (zero : ∀ j,line T j) (many : ∀ j,3≤(vals T j).card)
    (lt : mass T < 2^(Fintype.card J+1)) (i : J) :
    ∃ o a b : J → α,Cover T i o a b := by
  obtain ⟨r,p,q,rp,rq,pq,e,u,v⟩ := chooseTwo zero many lt i
  have d (y) (hy : y ∈ vals T i) (l : light T i y) (j : J) (ne : j≠i) :
      (vals (pin T i y) j).card=2 :=
    binary (univ.erase i) (pin_nz hy) (fun k hk => pin_line (mem_erase.mp hk).1 (zero k) y)
      l j (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have f (j : J) : ∃ x y z : α,x≠y ∧ x≠z ∧ y≠z ∧ vals T j={x,y,z} ∧
      (j=i → y=p ∧ z=q) ∧
      (j≠i → vals (pin T i p) j={x,y} ∧ vals (pin T i q) j={x,z}) := by
    by_cases ne : j=i
    · subst j;exact ⟨r,p,q,rp,rq,pq,e,fun _ => ⟨rfl,rfl⟩,fun n => (n rfl).elim⟩
    have un := vals_union (zero i) e j ne
    obtain ⟨x,y,z,xy,xz,yz,ma,mb,t⟩ := pairs _ _ (d p (by simp [e]) u j ne)
      (d q (by simp [e]) v j ne) (by rw [←un];exact ternary zero many lt j)
    exact ⟨x,y,z,xy,xz,yz,un.trans t,fun h => (ne h).elim,fun _ => ⟨ma,mb⟩⟩
  choose o a b oa ob ab sizes atI away using f
  obtain ⟨ai,bi⟩ := atI i rfl
  exact ⟨o,a,b,fun j => ⟨oa j,ob j,ab j⟩,sizes,ai.symm ▸ u,bi.symm ▸ v,
    fun j n => by rw [ai];exact (away j n).1,fun j n => by rw [bi];exact (away j n).2⟩

end DirectBox52
#print axioms DirectBox52.pairs
#print axioms DirectBox52.buildCover

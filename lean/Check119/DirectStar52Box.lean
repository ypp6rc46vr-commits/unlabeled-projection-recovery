import Check119.DirectStar52Flip
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
namespace DirectStar52
open P50 Finset Submodule Module
noncomputable section
open scoped Classical
variable {q d : ℕ}
variable (w : Vert q → Vec d)

def X (s : Face q) := if s.val.card%2=1 then ∑ i ∈ s.val,w (.inl i) else ∑ i ∈ s.val,w (.inr i)
def Y (s : Face q) := if s.val.card%2=1 then ∑ i ∈ s.val,w (.inr i) else ∑ i ∈ s.val,w (.inl i)

theorem unique (li : LinearIndependent ℝ w) (s t : Finset (Vert q))
    (eq : ∑ i ∈ s,w i = ∑ i ∈ t,w i) : s=t := by
  let f (s : Finset (Vert q)) (i : Vert q) := if i∈s then (1:ℝ) else 0
  have h (a) : ∑ i,f a i • w i = ∑ i ∈ a,w i := by
    simp only [f,ite_smul,one_smul,zero_smul,sum_ite_mem,univ_inter]
  have p := Fintype.linearIndependent_iffₛ.mp li (f s) (f t) ((h s).trans (eq.trans (h t).symm))
  ext i
  by_cases a : i∈s <;> by_cases b : i∈t <;> simp_all only [f,iff_self]
  · simpa [f,a,b] using p i
  simpa [f,a,b] using p i

theorem eq_face (li : LinearIndependent ℝ w) (s t : Face q)
    (a b : Fin q ↪ Vert q) (h : (∑ i ∈ s.val,w (a i))=∑ i ∈ t.val,w (b i)) :
    s.val.card=t.val.card ∧ s.val.map a=t.val.map b := by
  rw [←sum_map,←sum_map] at h
  have e := unique w li _ _ h
  exact ⟨by simpa only [card_map] using congrArg Finset.card e,e⟩

theorem disjoint_faces (s t : Face q) :
    Finset.map (Function.Embedding.inl : Fin q ↪ Vert q) s.val ≠ t.val.map Function.Embedding.inr := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr s.property
  intro e
  have m := mem_map_of_mem (Function.Embedding.inl : Fin q ↪ Vert q) hi
  rw [e] at m
  obtain ⟨j,_,u⟩ := mem_map.mp m
  cases u

theorem off (li : LinearIndependent ℝ w) (s t : Face q) : X w s ≠ Y w t := by
  intro e
  unfold X Y at e
  split_ifs at e with a b
  · exact disjoint_faces s t (eq_face w li s t .inl .inr e).2
  · have := (eq_face w li s t .inl .inl e).1;omega
  · have := (eq_face w li s t .inr .inr e).1;omega
  exact disjoint_faces t s (eq_face w li s t .inr .inl e).2.symm

theorem flip_sub (f : Fin q → Vec d) (i : Fin q) (s : Finset (Fin q)) :
    ((∑ k ∈ s,f k) - ∑ k ∈ flip i s,f k)=f i ∨
    ((∑ k ∈ s,f k) - ∑ k ∈ flip i s,f k)= -f i := by
  by_cases h : i∈s
  · left;rw [flip,if_pos h,←sum_erase_add s f h];abel
  right;rw [flip,if_neg h,sum_insert h];abel

theorem step_mem (i j : Fin q) (s : Face q) (A : Submodule ℝ (Vec d))
    (a : w (.inl i)∈A) (b : w (.inr j)∈A) : X w s - Y w (pairing i j s) ∈ A := by
  unfold X Y
  rw [applied]
  by_cases h : s.val={i}
  · rw [h,go,if_pos rfl]
    simpa using A.sub_mem a b
  rw [go,if_neg h]
  by_cases k : s.val.card%2=1
  · have n : (flip i s.val).card%2≠1 := fun t => (flip_odd _ _).mp t k
    rw [if_pos k,if_pos k,if_neg n]
    rcases flip_sub (fun x => w (.inl x)) i s.val with e|e
    · rw [e];exact a
    rw [e];exact A.neg_mem a
  rw [if_neg k,if_neg k,if_pos ((flip_odd _ _).mpr k)]
  rcases flip_sub (fun x => w (.inr x)) j s.val with e|e
  · rw [e];exact b
  rw [e];exact A.neg_mem b

end
end DirectStar52
#print axioms DirectStar52.unique
#print axioms DirectStar52.eq_face
#print axioms DirectStar52.disjoint_faces
#print axioms DirectStar52.off
#print axioms DirectStar52.flip_sub
#print axioms DirectStar52.step_mem

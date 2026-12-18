import Check119.Axis51Dim
set_option maxHeartbeats 750000
namespace Axis51
noncomputable section
open P50 Finset Module
variable {A B C : Block} {I : Type} [Fintype I]

def users (g : P50.Perm 4) (σ : I → P50.Perm 4) (A : Block) : Finset I := by
  classical
  exact univ.filter (fun i => emb g (flag A) ∈ L (σ i))

theorem memUsers (g : P50.Perm 4) (σ : I → P50.Perm 4) (A : Block) (i : I) :
    i ∈ users g σ A ↔ emb g (flag A) ∈ L (σ i) := by
  classical
  simp [users]

theorem cap (g : P50.Perm 4) (σ : I → P50.Perm 4) {b : ℕ}
    (edge : ∀ a c, (univ.filter fun i => σ i a=c).card ≤ b)
    (dis : ∀ i a,g a ≠ σ i a) (a : A.card=2) : (users g σ A).card ≤ b := by
  obtain ⟨x,y,_,e⟩ := card_eq_two.mp a
  refine (card_le_card ?_).trans (edge x (g y))
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,forces (dis i) ((memUsers _ _ _ _).mp hi) e⟩

theorem twoRows (g : P50.Perm 4) (σ : I → P50.Perm 4) {b : ℕ}
    (size : b < Fintype.card I) (edge : ∀ a c, (univ.filter fun i => σ i a=c).card ≤ b)
    (dis : ∀ i a,g a ≠ σ i a) (dim : ∀ i,F51.count (L g ⊓ L (σ i))=2) :
    ∃ i j A, A.card=2 ∧ emb g (flag A) ∈ (L g ⊓ L (σ i) : F51.Sub) ∧ j ∉ users g σ A := by
  have t := Fintype.card_pos_iff.mp (Nat.zero_le b |>.trans_lt size)
  obtain ⟨i⟩ := t
  obtain ⟨A,a,z⟩ := jointFlag (dis i) (dim i)
  have lt := (cap g σ edge dis a).trans_lt size
  rw [←card_univ] at lt
  obtain ⟨j,_,n⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨i,j,A,a,z,n⟩

theorem two (g : P50.Perm 4) (σ : I → P50.Perm 4) {b : ℕ}
    (size : b < Fintype.card I) (edge : ∀ a c, (univ.filter fun i => σ i a=c).card ≤ b)
    (dis : ∀ i a,g a ≠ σ i a) (dim : ∀ i,F51.count (L g ⊓ L (σ i))=2) :
    ∃ i j, ¬ (L g ⊓ L (σ i)) ≤ L (σ j) := by
  obtain ⟨i,j,A,_,z,n⟩ := twoRows g σ size edge dis dim
  exact ⟨i,j,fun e => n ((memUsers _ _ _ _).mpr (e z))⟩

theorem three (g : P50.Perm 4) (σ : I → P50.Perm 4) {b : ℕ}
    (size : 2*b < Fintype.card I) (edge : ∀ a c, (univ.filter fun i => σ i a=c).card ≤ b)
    (dis : ∀ i a,g a ≠ σ i a) (dim : ∀ i,F51.count (L g ⊓ L (σ i))=2) :
    ∃ i j k, 4 ≤ F51.count ((L g ⊓ L (σ i)) ⊔ (L g ⊓ L (σ j)) ⊔ (L g ⊓ L (σ k))) := by
  classical
  obtain ⟨i,j,A,a,x,n⟩ := twoRows g σ (by omega) edge dis dim
  obtain ⟨B,d,y⟩ := jointFlag (dis j) (dim j)
  have ab : A ≠ B := by
    rintro rfl
    exact n ((memUsers _ _ _ _).mpr y.2)
  have lt : (users g σ A ∪ users g σ B).card < (univ : Finset I).card := by
    rw [card_univ]
    exact (card_union_le _ _).trans_lt ((Nat.add_le_add (cap _ _ edge dis a)
      (cap _ _ edge dis d)).trans_lt (by omega))
  obtain ⟨k,_,u⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨C,c,z⟩ := jointFlag (dis k) (dim k)
  have ac : A ≠ C := by
    rintro rfl
    exact u (mem_union_left _ ((memUsers _ _ _ _).mpr z.2))
  have bc : B ≠ C := by
    rintro rfl
    exact u (mem_union_right _ ((memUsers _ _ _ _).mpr z.2))
  refine ⟨i,j,k,dim4 g a d c ab ac bc _ ?_ ?_ ?_ ?_⟩
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left
      ⟨(graph g _).mpr (fun _ => rfl),(graph (σ i) _).mpr (fun _ => rfl)⟩)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left x)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right y)
  exact Submodule.mem_sup_right z

end
end Axis51
#print axioms Axis51.memUsers
#print axioms Axis51.cap
#print axioms Axis51.twoRows
#print axioms Axis51.two
#print axioms Axis51.three

import Check119.StocFar
import Check119.StocExposeSize
namespace StocTilt119
open StocExpose119 Finset
variable {D Q I : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] {m h : ℕ}

def chooseShift (h : ℕ) (X : I → Fin m → D) (tag : I → Fin m → Q)
    (de : D ≃ Fin (Fintype.card D)) (ie : Index m Q ≃ Fin (Fintype.card (Index m Q))) :=
  run (fun i : I × I => X i.1) (fun i => X i.2) (fun i => tag i.1) (fun i => tag i.2)
    (fun i k => if i.1 = i.2 then false else reject m (Fintype.card D) h k) (scan de) (scan ie)

theorem choose_near (hn : 2 ≤ Fintype.card D) (hh : 4 ≤ h) (hm : 0 < m)
    (hs : Fintype.card D ≤ Fintype.card I) (hq : Fintype.card Q ≤ Fintype.card I)
    (cut : (2*(Fintype.card I)^2)^(16*h^2) < Fintype.card D ^ m)
    (X : I → Fin m → D) (tag : I → Fin m → Q)
    (agree : ∀ i j, i ≠ j → 4*h*(univ.filter fun k => tag i k = tag j k).card ≤ m)
    (de : D ≃ Fin (Fintype.card D)) (ie : Index m Q ≃ Fin (Fintype.card (Index m Q))) :
    let z := chooseShift h X tag de ie
    (∀ i j, i ≠ j → Near h (shifted (X i) (tag i) z.1) (shifted (X j) (tag j) z.1)) ∧
    z.2 ≤ poly (m*Fintype.card I) := by
  intro z
  obtain ⟨hgood,hcost⟩ := output_size
    (fun i : I × I => X i.1) (fun i => X i.2) (fun i => tag i.1) (fun i => tag i.2)
    (fun i k => if i.1 = i.2 then false else reject m (Fintype.card D) h k) de ie
    (Fintype.card I) hm hs hq (by rw [Fintype.card_prod,sq])
    (initial hn hh (by omega) cut X tag agree)
  refine ⟨fun i j ne => (near_iff hm _ _).mpr (lt_of_not_ge ?_),hcost⟩
  exact fun g => hgood (i,j) ((fail_iff hn hh X tag i j z.1).mpr ⟨ne,g⟩)
end StocTilt119
#print axioms StocTilt119.choose_near

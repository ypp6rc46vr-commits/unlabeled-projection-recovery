import Check119.Triple51Select
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Triple51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B C H : Sub}
open Finset
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {σ : I → P50.Perm 4}

theorem many (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=4) (hd : 4≤d)
    (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (S : Finset I) (two : ∀ i∈S, P50.rank X Y (σ i)=2) (big : 6*(d-1)<2*S.card+3) :
    Cert (K X Y) := by
  obtain ⟨i,hi,j,hj,k,hk,ik,jk,types⟩ := select edge S big (by omega)
  exact actual cx cy r (two i hi) (two j hj) (two k hk) ik jk types

theorem cert (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) (r : dim X Y=4) (hd : 4≤d)
    (edge : ∀ a b,(univ.filter fun i => σ i a=b).card ≤ d-1)
    (big : 3*d-4 ≤ (univ.filter (fun i => P50.rank X Y (σ i)=2)).card) :
    ∃ E : FieldQ, Gen E (K X Y) ∧ trdeg ℚ E ≤ (6 : Cardinal) := by
  apply many cx cy r hd edge (univ.filter (fun i => P50.rank X Y (σ i)=2))
    (fun _ h => (mem_filter.mp h).2)
  omega

end
end Triple51
#print axioms Triple51.many
#print axioms Triple51.cert

import Check119.Direct52Upper
import Check119.DirectStar52Main
import Check119.HeptTri52Orth
import Check119.Q122CountSpark
set_option maxHeartbeats 1600000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}
variable {I : Type} {n : ℕ} {v : I × Fin d → ℝ} {X Y : Fin n → Vec d}
  {g : Fin q → Equiv.Perm (Fin n)}

open MeasureTheory

theorem maximum (hq : 3 ≤ q) (hd : 2*q ≤ d) :
    IsGreatest {m : ℕ | ∃ w : Fin m × Fin d → ℝ, AlgebraicIndependent ℚ w ∧ Admits q w} (q*(d-1)+1) ∧
    (∀ w : Fin (q*(d-1)+1) × Fin d → ℝ,AlgebraicIndependent ℚ w → Admits q w) := by
  have ok := DirectStar52.realize hq hd
  obtain ⟨w,alg⟩ := (Q122.ae_independent (Fin (q*(d-1)+1) × Fin d)).exists
  refine ⟨⟨⟨w,alg,ok w alg⟩,?_⟩,ok⟩
  rintro m ⟨u,t,h⟩
  simpa using upper hq t h

theorem seven [Fintype I] (alg : AlgebraicIndependent ℚ v)
    (A B : Side 6 d) (off : ∀ i k,A i≠B k) (agree : Flag50.Match v A B)
    (cx : ∑ i,A i=0) (r : dim A B=6) (p t l : Perm 6)
    (a : rank A B p=2) (b : rank A B t=2) (c : rank A B l=2)
    (link : Hept52.count (L p ⊓ L t ⊓ L l)=1) :
    Fintype.card I ≤ 3*(d-1)+1 := by
  have size : Hept52.count (L p ⊔ L t ⊔ L l)=13 := by
    have := HeptTri52.orth p t l;omega
  have sp : L p ⊔ L t ⊔ L l = Hept52.W := eq_of_le_of_finrank_eq
    (sup_le (sup_le (Hept52.L_le _) (Hept52.L_le _)) (Hept52.L_le _)) (size.trans Hept52.W_dim.symm)
  let f : Fin 3 → Perm 6 := ![p,t,l]
  have eq : (⨆ i,plane A B (f i))=Hept52.W.map (T A B) := by
    rw [←sp,Submodule.map_sup,Submodule.map_sup,imageL,imageL,imageL]
    change (⨆ i,line A B (f i)) = _
    refine le_antisymm (iSup_le ?_) (sup_le (sup_le (le_iSup (fun i => line A B (f i)) 0)
      (le_iSup (fun i => line A B (f i)) 1)) (le_iSup (fun i => line A B (f i)) 2))
    intro i
    fin_cases i
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    exact le_sup_right
  have e : finrank ℝ (Hept52.W.map (T A B))=6 := by
    have h := P50.slice Hept52.W (T A B)
    rw [Hept52.W_dim,inf_comm] at h
    have k : 6 + finrank ℝ (K A B)=13 := by have h := dimK A B cx; rw [r] at h;exact h
    change finrank ℝ (Hept52.W.map (T A B))+finrank ℝ (K A B)=13 at h
    omega
  apply upper (q:=3) (by decide) alg
  refine ⟨7,by decide,by decide,A,B,f,off,agree,?_,by rw [eq,e],?_⟩
  · intro j
    fin_cases j
    · exact a
    · exact b
    exact c
  intro i k
  rw [eq]
  refine ⟨(Pi.single i 1,Pi.single k 1),?_,?_⟩
  · simp [Hept52.W,LinearMap.mem_ker,P50.mass,Pi.single_apply]
  simp [T,comb,Pi.single_apply,ite_smul,sub_eq_add_neg]
end Direct52

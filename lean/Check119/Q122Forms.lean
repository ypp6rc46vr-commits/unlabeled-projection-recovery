import Check119.Q122Orth
import Check119.Q122Moment
import Check119.Q122ParamPair
namespace Q122
open Cube122 Module Finset Algebra Tri119
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

abbrev Four (V : Type) [AddCommGroup V] [Module ℝ V] := S → Dual ℝ V
def mix (f : Four V) : Forms V := fun i => f i.castSucc + f 3

omit [FiniteDimensional ℝ V] in
theorem mix_sum (f : Four V) (c : ∑ i, f i = 0) (z : V) :
    (∑ i,mix f i z) = 2*f 3 z ∧ (∑ i,(mix f i z)^2) = ∑ i,(f i z)^2 := by
  have a := DFunLike.congr_fun c z
  simp only [Fin.sum_univ_four,LinearMap.add_apply,LinearMap.zero_apply] at a
  simp only [Fin.sum_univ_four,Fin.sum_univ_three,mix,LinearMap.add_apply]
  change (f 0 z+f 3 z)+(f 1 z+f 3 z)+(f 2 z+f 3 z)=_ ∧
    (f 0 z+f 3 z)^2+(f 1 z+f 3 z)^2+(f 2 z+f 3 z)^2=_
  constructor
  · linarith
  · linear_combination (2*f 3 z)*a

omit [FiniteDimensional ℝ V] in
theorem mix_mem (f : Four V) (c : ∑ i,f i=0) (z : V) (K : IntermediateField ℚ ℝ)
    (h : ∀ i,mix f i z ∈ K) : ∀ i,f i z ∈ K := by
  have a : f 3 z ∈ K := by
    rw [show f 3 z = (∑ i,mix f i z)/2 by linarith [(mix_sum f c z).1]]
    exact K.div_mem (K.sum_mem (fun i _ => h i)) (by norm_num)
  have e (i : Fin 3) : f i.castSucc z ∈ K := by
    simpa [mix] using K.sub_mem (h i) a
  intro i;fin_cases i
  · exact e 0
  · exact e 1
  · exact e 2
  · exact a

def joint (f g : Four V) := ∀ z, (∀ i,f i z=0) → (∀ i,g i z=0) → z=0
def FieldCost (f g : Four V) (r t : ℕ) :=
  ∃ K : IntermediateField ℚ ℝ, trdeg ℚ K ≤ (t:Cardinal) ∧
    ∃ b : Basis (Fin r) ℝ V, ∀ j i, f i (b j) ∈ K ∧ g i (b j) ∈ K

theorem iso (f g : Four V) (c : ∑ i,f i=0) (e : ∑ i,g i=0)
    (sep : joint f g) (sq : ∀ z,(∑ i,(f i z)^2)=∑ i,(g i z)^2) :
    finrank ℝ V ≤ 3 ∧ (finrank ℝ V = 3 → FieldCost f g 3 3) := by
  have q (z) : (∑ i,(mix f i z)^2)=∑ i,(mix g i z)^2 := by
    rw [(mix_sum _ c _).2,(mix_sum _ e _).2,sq]
  have sep' : full (mix f) := by
    intro z hz
    have fy := (mix_sum f c z).2
    simp [hz] at fy
    have zy := fy.trans (sq z)
    apply sep z
    · exact fun i => sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j z))).mp fy.symm i (mem_univ _))
    · exact fun i => sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j z))).mp zy.symm i (mem_univ _))
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_injective (full_inj _ sep'),fun r => ?_⟩
  obtain ⟨K,hK,b,hb⟩ := orth _ _ sep' r q
  exact ⟨K,by simpa using hK,b,fun j i => ⟨mix_mem f c _ K (fun l => (hb j l).1) i,
    mix_mem g e _ K (fun l => (hb j l).2) i⟩⟩
end
end Q122
#print axioms Q122.iso

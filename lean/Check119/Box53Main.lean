import Check119.Box53Polar
set_option maxHeartbeats 1200000
namespace Box53
noncomputable section
open P50 Submodule Module Finset
open scoped Classical
variable {d : ℕ} {a b : Fin 3 → Vec d}



theorem test {x y : Vec d} (n : x ∉ span ℝ {y}) : ∃ f : Form d,f x≠0 ∧ f y=0 := by
  obtain ⟨f,k,t⟩ := Direct52.avoid (span ℝ {y}) {x} (by simpa using n)
  exact ⟨f,t x (mem_singleton_self _),k (subset_span (Set.mem_singleton _))⟩

theorem distinct (nz : ∀ i,a i≠0)
    (wide : 2 ≤ finrank ℝ (span ℝ (Set.range a))) (same : Same a b)
    {t : Fin 3 → ℝ} (change : ∀ i,t i≠1) (scale : ∀ i,b i=t i • a i) :
    ∀ i j,i≠j → a i ∉ span ℝ {a j} := by
  intro i j ne sameLine
  have out : ∃ k,a k ∉ span ℝ {a j} := by
    by_contra! h
    have le : span ℝ (Set.range a) ≤ span ℝ {a j} :=
      span_le.mpr (by rintro _ ⟨k,rfl⟩;exact h k)
    have u := finrank_mono le
    rw [finrank_span_singleton (nz j)] at u
    omega
  obtain ⟨k,hk⟩ := out
  have k1 : k≠i := fun e => hk (e.symm ▸ sameLine)
  have k2 : k≠j := fun e => hk (by rw [e];exact subset_span (Set.mem_singleton _))
  obtain ⟨f,n,z⟩ := test hk
  have u : f (a i)=0 := by
    obtain ⟨s,e⟩ := mem_span_singleton.mp sameLine
    rw [←e,map_smul,z,smul_zero]
  have d := linear nz same scale f
  rw [sum_eq_single_of_mem k (mem_univ _)] at d
  · exact mul_ne_zero (sub_ne_zero.mpr (change k).symm) n d
  intro l _ lne
  have all : ∀ i j k l : Fin 3,i≠j → k≠i → k≠j → l≠k → l=i ∨ l=j := by decide
  rcases all i j k l ne k1 k2 lne with rfl|rfl <;> simp [u,z]

theorem minusAll (nz : ∀ i,a i≠0)
    (wide : 2 ≤ finrank ℝ (span ℝ (Set.range a))) (same : Same a b)
    {t : Fin 3 → ℝ} (change : ∀ i,t i≠1) (scale : ∀ i,b i=t i • a i) :
    ∀ i,t i= -1 := by
  have apart := distinct nz wide same change scale
  intro i
  have all : ∀ i : Fin 3,∃ j k : Fin 3,i≠j ∧ i≠k ∧ ∀ l,l≠i → l=j ∨ l=k := by decide
  obtain ⟨j,k,ij,ik,pair⟩ := all i
  obtain ⟨f,nf,zf⟩ := test (apart i j ij)
  obtain ⟨g,ng,zg⟩ := test (apart i k ik)
  have h := polar nz same scale f g
  rw [sum_eq_single_of_mem i (mem_univ _)] at h
  · have q := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ng)).resolve_right nf
    have r := sub_ne_zero.mpr (change i)
    have m : (t i-1)*(t i+1)=0 := by linear_combination -q
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp m).resolve_left r)
  intro l _ n
  rcases pair l n with rfl|rfl <;> simp [zf,zg]

theorem separate (a b : Fin 3 → P50.Vec d) (nz : ∀ i,a i≠0)
    (wide : 2 ≤ finrank ℝ (span ℝ (Set.range a)))
    (scale : ∀ i,∃ t:ℝ,t≠0 ∧ t≠1 ∧ b i=t • a i) :
    ∃ F : P50.Vec d → ℝ, alt F a≠alt F b := by
  by_contra! same
  choose t _n ch s using scale
  have neg := minusAll nz wide same ch s
  obtain ⟨f,n⟩ := generic nz
  have p := (invariants same f n).1
  have ne : prod3 f a ≠ 0 := mul_ne_zero (mul_ne_zero (n 0) (n 1)) (n 2)
  have q : prod3 f b = -prod3 f a := by simp [prod3,s,neg]
  exact ne (by linarith)

end
end Box53
#print axioms Box53.test
#print axioms Box53.distinct
#print axioms Box53.minusAll
#print axioms Box53.separate

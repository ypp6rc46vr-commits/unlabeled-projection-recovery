import Check119.Box53Moment
set_option maxHeartbeats 1200000
namespace Box53
noncomputable section
open P50 Submodule Module Finset
open scoped Classical
variable {d : ℕ} {a b : Fin 3 → Vec d}



theorem generic (nz : ∀ i,a i≠0) : ∃ f : Form d,∀ i,f (a i)≠0 := by
  obtain ⟨f,_,n⟩ := Direct52.avoid (⊥ : Direct52.Space d) (univ.image a)
    (fun x h => by obtain ⟨i,_,rfl⟩ := mem_image.mp h;exact nz i)
  exact ⟨f,fun i => n (a i) (mem_image_of_mem a (mem_univ _))⟩

theorem perturb (nz : ∀ i,a i≠0) (f : Form d) :
    ∃ h : Form d,(∀ i,h (a i)≠0) ∧ (∀ i,(h+f) (a i)≠0) ∧ (∀ i,(h-f) (a i)≠0) := by
  obtain ⟨g,n⟩ := generic nz
  let r (i : Fin 3) := f (a i) / g (a i)
  obtain ⟨c,_,good⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset
    (insert 0 (univ.image r ∪ univ.image (fun i => -r i)))
  have nc : c≠0 := fun e => good (mem_insert.mpr (Or.inl e))
  refine ⟨c • g,fun i => mul_ne_zero nc (n i),?_,?_⟩
  · intro i e
    change c*g (a i)+f (a i)=0 at e
    apply good
    refine mem_insert_of_mem (mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,?_⟩)))
    dsimp only [r]
    rw [←neg_div,div_eq_iff (n i)]
    linarith
  intro i e
  change c*g (a i)-f (a i)=0 at e
  apply good
  exact mem_insert_of_mem (mem_union.mpr (Or.inl (mem_image.mpr
    ⟨i,mem_univ _,(div_eq_iff (n i)).mpr (sub_eq_zero.mp e).symm⟩)))

theorem extend (nz : ∀ i,a i≠0) (same : Same a b) (f : Form d) :
    sum3 f a=sum3 f b ∧ sq3 f a=sq3 f b := by
  obtain ⟨h,n,p,q⟩ := perturb nz f
  obtain ⟨_,s,u⟩ := invariants same _ n
  obtain ⟨_,s',v⟩ := invariants same _ p
  have w := (invariants same _ q).2.2
  simp only [sum3,sq3,LinearMap.add_apply,LinearMap.sub_apply] at s u s' v w ⊢
  constructor
  · linear_combination s' - s
  linear_combination (v + w)/2 - u

theorem linear (nz : ∀ i,a i≠0) (same : Same a b)
    {t : Fin 3 → ℝ} (scale : ∀ i,b i=t i • a i) (f : Form d) :
    ∑ i,(1-t i)*f (a i)=0 := by
  have h := (extend nz same f).1
  simp only [Fin.sum_univ_three,sum3,scale,map_smul,smul_eq_mul] at h ⊢
  linear_combination h

theorem polar (nz : ∀ i,a i≠0) (same : Same a b)
    {t : Fin 3 → ℝ} (scale : ∀ i,b i=t i • a i) (f g : Form d) :
    ∑ i,(1-(t i)^2)*f (a i)*g (a i)=0 := by
  have h := (extend nz same (f+g)).2
  have p := (extend nz same f).2
  have q := (extend nz same g).2
  simp only [Fin.sum_univ_three,sq3,scale,LinearMap.add_apply,map_smul,smul_eq_mul] at h p q ⊢
  linear_combination (h-p-q)/2

end
end Box53
#print axioms Box53.generic
#print axioms Box53.perturb
#print axioms Box53.extend
#print axioms Box53.linear
#print axioms Box53.polar

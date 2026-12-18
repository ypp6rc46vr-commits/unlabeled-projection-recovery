import Check119.Seven53Grow
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
namespace Seven53
open P50 Module Submodule Set Algebra
noncomputable section
variable {E F : FieldQ} {A B C : Sub} {t : ℕ}

abbrev W : Sub := LinearMap.ker mass
def one (j : Fin 7) : Coef 6 := Pi.single j 1

theorem one_mem (E : FieldQ) (i j : Fin 7) : one i j ∈ E := by
  simp only [one,Pi.single_apply];split
  · exact E.one_mem
  exact E.zero_mem

theorem all_one : span ℝ (range one) = ⊤ := by
  apply top_unique
  intro x _
  exact (mem_span_range_iff_exists_fun ℝ).mpr ⟨x,by ext j;simp [one,Finset.sum_apply,Pi.single_apply]⟩

theorem L_gen (E : FieldQ) (g : Perm 6) : Gen E (L g) := by
  refine ⟨range (emb g ∘ one),?_,?_⟩
  · rintro _ ⟨i,rfl⟩ j
    exact ⟨one_mem E _ _,one_mem E _ _⟩
  rw [range_comp,←Submodule.map_span,all_one,Submodule.map_top]
  rfl

theorem L_le (g : Perm 6) : L g ≤ W := by
  rintro _ ⟨u,rfl⟩
  simp [W,LinearMap.mem_ker,emb,mass,Equiv.sum_comp]

def pt : Dom := (one 0,0)
theorem pt_mass : mass pt = 1 := by simp [mass,pt,one,Pi.single_apply]

theorem W_dim : finrank ℝ W = 13 := by
  have onto : Function.Surjective (mass (n:=6)) :=
    fun a => ⟨a • pt,by rw [map_smul,pt_mass,smul_eq_mul,mul_one]⟩
  have q := (mass (n:=6)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,finrank_prod,finrank_pi,Fintype.card_fin] at q
  change 1 + finrank ℝ W = 7+7 at q;omega

theorem W_gen (E : FieldQ) : Gen E W := by
  let f : Dom →ₗ[ℝ] Dom := LinearMap.id - mass.smulRight pt
  have eq (x) : f x=x-mass x • pt := rfl
  refine ⟨f '' (R E : Set Dom),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have m : mass x ∈ E := E.sub_mem (E.sum_mem fun j _ => (hx j).1) (E.sum_mem fun j _ => (hx j).2)
    have b : pt ∈ R E := fun j => ⟨one_mem _ _ _,E.zero_mem⟩
    rw [eq]
    exact (R E).sub_mem hx ((R E).smul_mem (⟨mass x,m⟩ : E) b)
  rw [←Submodule.map_span,show span ℝ (R E : Set Dom) = ⊤ from R_top E,Submodule.map_top]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rw [W,LinearMap.mem_ker,eq,map_sub,map_smul,pt_mass,smul_eq_mul,mul_one,sub_self]
  intro hx
  exact ⟨x,by rw [eq,LinearMap.mem_ker.mp hx,zero_smul,sub_zero]⟩

def diag : Dom := (fun _ => 1,fun _ => 1)
def base : Sub := span ℝ {diag}
theorem base_gen (E : FieldQ) : Gen E base :=
  ⟨{diag},singleton_subset_iff.mpr fun _ => ⟨E.one_mem,E.one_mem⟩,rfl⟩
theorem base_dim : finrank ℝ base = 1 :=
  finrank_span_singleton (v:=diag) (by intro e;have h := congrFun (congrArg Prod.fst e) 0;simp [diag] at h)
theorem base_L (g : Perm 6) : base ≤ L g := (span_singleton_le_iff_mem _ _).mpr ((graph g _).mpr fun _ => rfl)
theorem base_K {d : ℕ} {X Y : Side 6 d} (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0) : base ≤ K X Y := by
  apply (span_singleton_le_iff_mem _ _).mpr
  exact ⟨LinearMap.mem_ker.mpr (by simp [T,comb,diag,cx,cy]), LinearMap.mem_ker.mpr (by simp [mass,diag])⟩
end
end Seven53

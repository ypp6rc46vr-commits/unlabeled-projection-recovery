import Check119.P50Match
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace P50
open Module Submodule Set Finset
noncomputable section
variable {d n : ℕ}
abbrev Coef (n : ℕ) := Fin (n+1) → ℝ
abbrev Pair (n : ℕ) := Coef n × Coef n

def comb (X : Side n d) : Coef n →ₗ[ℝ] Vec d where
  toFun x := ∑ j,x j • X j
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_smul]

theorem im_comb (X : Side n d) : LinearMap.range (comb X) = span ℝ (Set.range X) := by
  ext x;exact (mem_span_range_iff_exists_fun ℝ).symm

def T (X Y : Side n d) := (comb X).coprod (-(comb Y))

theorem im_T (X Y : Side n d) : LinearMap.range (T X Y) = hull X Y := by
  rw [hull,span_union,←im_comb,←im_comb]
  ext x;rw [Submodule.mem_sup]
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    exact ⟨_,⟨u,rfl⟩,_,⟨-v,rfl⟩,by simp [T]⟩
  rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
  exact ⟨(u,-v),by simp [T]⟩

def mass : Pair n →ₗ[ℝ] ℝ where
  toFun z := (∑ i,z.1 i)-(∑ i,z.2 i)
  map_add' _ _ := by simp [sum_add_distrib];ring
  map_smul' _ _ := by simp [mul_sum,mul_sub]

def K (X Y : Side n d) : Submodule ℝ (Pair n) := LinearMap.ker (T X Y) ⊓ LinearMap.ker mass

theorem slice {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : Submodule ℝ V) (f : V →ₗ[ℝ] W) :
    finrank ℝ (A.map f) + finrank ℝ (A ⊓ LinearMap.ker f : Submodule ℝ V) = finrank ℝ A := by
  have a := (f.comp A.subtype).finrank_range_add_finrank_ker
  have b := (Submodule.equivMapOfInjective _ A.subtype_injective
    (LinearMap.ker (f.comp A.subtype))).finrank_eq
  rw [LinearMap.range_comp,range_subtype,b] at a
  have h : (LinearMap.ker (f.comp A.subtype)).map A.subtype = A ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩;exact ⟨u.property,h⟩
    exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  rw [h] at a
  exact a

theorem dimK (X Y : Side n d) (cx : ∑ i,X i=0) :
    dim X Y + finrank ℝ (K X Y) = 2*n+1 := by
  have t := (T X Y).finrank_range_add_finrank_ker
  rw [im_T,finrank_prod,finrank_pi,Fintype.card_fin] at t
  have s := slice (LinearMap.ker (T X Y)) mass
  have e : (LinearMap.ker (T X Y)).map mass = ⊤ := by
    apply top_unique
    intro a _
    refine ⟨(fun _ => a/(n+1),0),LinearMap.mem_ker.mpr ?_,?_⟩
    · simp [T,comb,←Finset.smul_sum,cx]
    simp [mass]
    field_simp
  rw [e,finrank_top,finrank_self] at s
  change 1 + finrank ℝ (K X Y) = _ at s
  unfold dim
  omega

def emb (s : Perm n) : Coef n →ₗ[ℝ] Pair n where
  toFun u := (u, fun j => u (s.symm j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def L (s : Perm n) := LinearMap.range (emb s)
theorem graph (s : Perm n) (x : Pair n) : x ∈ L s ↔ ∀ j,x.1 j=x.2 (s j) := by
  constructor
  · rintro ⟨u,rfl⟩ j; simp [emb]
  intro h
  refine ⟨x.1,Prod.ext rfl ?_⟩
  funext j
  simpa [emb] using h (s.symm j)

theorem dimL (s : Perm n) : finrank ℝ (L s) = n+1 := by
  have i : Function.Injective (emb s) := fun _ _ e => congrArg Prod.fst e
  rw [L,LinearMap.finrank_range_of_inj i,finrank_pi,Fintype.card_fin]

theorem imageL (X Y : Side n d) (s : Perm n) :
    (L s).map (T X Y) = line X Y s := by
  rw [L,←LinearMap.range_comp,line,←im_comb]
  congr 1
  apply LinearMap.ext
  intro u
  change (∑ i,u i • X i) + -(∑ i,u (s.symm i) • Y i) = ∑ i,u i • (X i - Y (s i))
  simp only [smul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg]
  rw [←Equiv.sum_comp s (fun i => u (s.symm i) • Y i)]
  simp

theorem intersect (X Y : Side n d) (s : Perm n) :
    rank X Y s + finrank ℝ (K X Y ⊓ L s : Submodule ℝ (Pair n)) = n+1 := by
  have h : L s ≤ LinearMap.ker mass := by
    rintro _ ⟨u,rfl⟩
    simp [LinearMap.mem_ker,emb,mass,Equiv.sum_comp]
  have b := slice (L s) (T X Y)
  rw [imageL,dimL,inf_comm] at b
  rw [K,inf_assoc,inf_eq_right.mpr h]
  exact b
end
end P50

import Check119.Direct52Model
import Check119.Direct52Exp
set_option maxHeartbeats 1400000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}
variable {I : Type} {n : ℕ} {v : I × Fin d → ℝ} {X Y : Fin n → Vec d}
  {g : Fin q → Equiv.Perm (Fin n)}

structure Grid (X Y : Fin n → Vec d) (g : Fin q → Equiv.Perm (Fin n)) (α : Type)
    (e : α → Vec d) (x y : Fin n → Fin q → α) : Prop where
  inj : Function.Injective e
  rep : ∀ i k, X i-Y k = decode (fun _ => e) (x i) - decode (fun _ => e) (y k)
  sameX : ∀ i j,X i=X j → x i=x j
  sameY : ∀ i j,Y i=Y j → y i=y j
  frozen : ∀ j i l,l≠j → x i l=y (g j i) l

theorem Config.grid (c : Config v X Y g) (hn : 0<n) :
    ∃ (α : Type) (_ : Fintype α) (e : α → Vec d) (x y : Fin n → Fin q → α),
      Grid X Y g α e x y := by
  let U (i) := plane X Y (g i)
  let C := fun i => ↥(U i)
  let A : (∀ i,C i) →ₗ[ℝ] Vec d := LinearMap.lsum ℝ C ℝ (fun i => (U i).subtype)
  have single (i) (x : U i) : A (Pi.single i x) = x.val := by
    simp only [A,LinearMap.lsum_piSingle];rfl
  have below : (⨆ i,U i) ≤ LinearMap.range A := by
    refine iSup_le fun i x hx => ⟨Pi.single i (⟨x,hx⟩ : U i),single _ _⟩
  have inj : Function.Injective A := by
    have ge : 2*q ≤ finrank ℝ (LinearMap.range A) := c.full.ge.trans (finrank_mono below)
    have h := A.finrank_range_add_finrank_ker
    have card : finrank ℝ (∀ i,C i)=2*q := by
      rw [finrank_pi_fintype]
      simp only [C,U,c.two,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    rw [←LinearMap.ker_eq_bot,←Submodule.finrank_eq_zero]
    omega
  let o : Fin n := ⟨0,hn⟩
  have pre (i) : ∃ z,A z=X i-Y o := below (c.covers i o)
  have pre' (k) : ∃ z,A z=Y k-Y o :=
    below (by simpa using (⨆ i,U i : Space d).sub_mem (c.covers o o) (c.covers o k))
  choose a ha using pre
  choose b hb using pre'
  let S := (univ : Finset (Fin n × Fin q)).image (fun t => (a t.1 t.2).val) ∪
     (univ : Finset (Fin n × Fin q)).image (fun t => (b t.1 t.2).val)
  let x (i) (j) : S := ⟨(a i j).val,mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)⟩
  let y (i) (j) : S := ⟨(b i j).val,mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)⟩
  refine ⟨S,inferInstance,Subtype.val,x,y,Subtype.val_injective,?_,?_,?_,?_⟩
  · intro i k
    have eq (z) : A z = ∑ j,(z j).val := by
      simp only [A,LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,
        LinearMap.proj_apply]; rfl
    change _ = (∑ j,(a i j).val) - (∑ j,(b k j).val)
    rw [←eq,←eq,ha,hb,sub_sub_sub_cancel_right]
  · intro i j eq
    have h : a i=a j := inj (by rw [ha,ha,eq])
    funext k
    exact Subtype.ext (congrArg (fun z : U k => z.val) (congrFun h k))
  · intro i j eq
    have h : b i=b j := inj (by rw [hb,hb,eq])
    funext k
    exact Subtype.ext (congrArg (fun z : U k => z.val) (congrFun h k))
  intro j i l ne
  let w : U j := ⟨X i-Y (g j i),subset_span (Set.mem_range_self i)⟩
  have u : a i-b (g j i) = Pi.single j w := inj (by
    rw [map_sub,ha,hb,sub_sub_sub_cancel_right,single])
  have t := congrFun u l
  rw [Pi.sub_apply,Pi.single_eq_of_ne ne] at t
  exact Subtype.ext (congrArg (fun u : U l => u.val) (sub_eq_zero.mp t))
end Direct52

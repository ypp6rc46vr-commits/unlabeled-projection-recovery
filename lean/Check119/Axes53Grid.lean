import Check119.Direct52Main
set_option maxHeartbeats 1300000
namespace AxisThree53
open P50 Finset Submodule Module Direct52
open scoped Classical
variable {d : ℕ} {X Y : Fin 7 → Vec d} {g : Fin 3 → Equiv.Perm (Fin 7)}
variable {α : Type} [Fintype α] [DecidableEq α] {x y : Fin 7 → Fin 3 → α} {e : α → Vec d}

structure Axes (X Y : Fin 7 → Vec d) (g : Fin 3 → Equiv.Perm (Fin 7)) : Prop where
  off : ∀ i j,X i≠Y j
  unit : ∀ j,finrank ℝ (plane X Y (g j))=1
  full : finrank ℝ (⨆ j,plane X Y (g j) : Space d)=3
  covers : ∀ i k, X i-Y k ∈ ⨆ j,plane X Y (g j)

theorem grid (c : Axes X Y g) (hn : 0<7) :
    ∃ (α : Type) (_ : Fintype α) (e : α → Vec d) (x y : Fin 7 → Fin 3 → α),
      Grid X Y g α e x y ∧ (∀ i j,e (x i j) ∈ plane X Y (g j)) ∧ (∀ i j,e (y i j) ∈ plane X Y (g j)) := by
  let U (i) := plane X Y (g i)
  let C := fun i => ↥(U i)
  let A : (∀ i,C i) →ₗ[ℝ] Vec d := LinearMap.lsum ℝ C ℝ (fun i => (U i).subtype)
  have single (i) (x : U i) : A (Pi.single i x) = x.val := by
    simp only [A,LinearMap.lsum_piSingle];rfl
  have below : (⨆ i,U i) ≤ LinearMap.range A := by
    refine iSup_le fun i x hx => ⟨Pi.single i (⟨x,hx⟩ : U i),single _ _⟩
  have inj : Function.Injective A := by
    have ge : 1*3 ≤ finrank ℝ (LinearMap.range A) := (show 1*3=finrank ℝ (⨆ j,plane X Y (g j) : Space d) from c.full.symm).le.trans (finrank_mono below)
    have h := A.finrank_range_add_finrank_ker
    have card : finrank ℝ (∀ i,C i)=1*3 := by
      rw [finrank_pi_fintype]
      simp only [C,U,c.unit,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    rw [←LinearMap.ker_eq_bot,←Submodule.finrank_eq_zero]
    omega
  let o : Fin 7 := ⟨0,hn⟩
  have pre (i) : ∃ z,A z=X i-Y o := below (c.covers i o)
  have pre' (k) : ∃ z,A z=Y k-Y o :=
    below (by simpa using (⨆ i,U i : Space d).sub_mem (c.covers o o) (c.covers o k))
  choose a ha using pre
  choose b hb using pre'
  let S := (univ : Finset (Fin 7 × Fin 3)).image (fun t => (a t.1 t.2).val) ∪
     (univ : Finset (Fin 7 × Fin 3)).image (fun t => (b t.1 t.2).val)
  let x (i) (j) : S := ⟨(a i j).val,mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)⟩
  let y (i) (j) : S := ⟨(b i j).val,mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)⟩
  refine ⟨S,inferInstance,Subtype.val,x,y,⟨Subtype.val_injective,?_,?_,?_,?_⟩,fun i j => (a i j).property,fun i j => (b i j).property⟩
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

open DirectBox52
omit [Fintype α] [DecidableEq α] in
theorem Apart (w : Grid X Y g α e x y) (c : Axes X Y g) (i k) : x i≠y k := by
  intro t
  exact c.off i k (sub_eq_zero.mp (by rw [w.rep,t,sub_self]))

omit [Fintype α] in
theorem norm_count (w : Grid X Y g α e x y) (c : Axes X Y g) (z) :
    (weight x y z).natAbs=freq x z + freq y z := by
  by_cases h : ∃ i,x i=z
  · obtain ⟨i,rfl⟩ := h
    have := missing y (x i) (fun k => (Apart w c i k).symm)
    simp [weight,this]
  push Not at h
  simp [weight,missing x z h]

theorem total_mass (w : Grid X Y g α e x y) (c : Axes X Y g) :
    DirectBox52.mass (weight x y)=14 := by
  simp [DirectBox52.mass,norm_count w c,sum_add_distrib,Direct52.total]

theorem labels (w : Grid X Y g α e x y) (c : Axes X Y g) (j) (i) :
    x i j ∈ vals (weight x y) j ∧ y i j ∈ vals (weight x y) j := by
  constructor
  · apply val_of
    intro n
    have := norm_count w c (x i);have := hit x i;omega
  apply val_of
  intro n
  have := norm_count w c (y i);have := hit y i;omega

theorem three (w : Grid X Y g α e x y) (c : Axes X Y g) (j : Fin 3) :
    3 ≤ (vals (weight x y) j).card := by
  set A := vals (weight x y) j
  let p := x 0 j
  have m (i) : x i j ∈ A := (labels w c j i).1
  have n (i) : y i j ∈ A := (labels w c j i).2
  have gap (i) : x i j ≠ y (g j i) j := by
    intro h
    apply Apart w c i (g j i)
    funext k
    by_cases eq : k=j
    · rw [eq,h]
    exact w.frozen j i k eq
  by_contra! small
  have easy : (A.erase p).card ≤ 1 := by
    rw [card_erase_of_mem (show p ∈ A from m 0)]
    omega
  have opp (i) : y (g j i) j=p ↔ x i j≠p := by
    refine ⟨fun eq t => gap i (t.trans eq.symm),?_⟩
    intro ne
    by_contra other
    exact gap i (card_le_one.mp easy _ (mem_erase.mpr ⟨ne,m i⟩) _ (mem_erase.mpr ⟨other,n _⟩))
  obtain ⟨l,h⟩ := exists_ne j
  have form (P : Fin 7 → Prop) [DecidablePred P] : (univ.filter P).card=∑ i,if P i then 1 else 0 := by simp
  have eq : (univ.filter fun i => x i j=p).card=(univ.filter fun i => y i j=p).card := by
    rw [form,form]
    exact Fintype.sum_equiv (g l) _ _ (fun i => by rw [w.frozen l i j h.symm])
  have rev : (univ.filter fun i => y i j=p).card=(univ.filter fun i => x i j≠p).card := by
    rw [form,form]
    exact (Fintype.sum_equiv (g j) _ _ (fun i => by simp [opp])).symm
  have count := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => x i j=p)
  rw [card_univ,Fintype.card_fin,eq,rev] at count
  change (univ.filter fun i => x i j≠p).card + (univ.filter fun i => x i j≠p).card = 7 at count
  rw [←two_mul] at count
  exact (by decide : ¬2 ∣ 7) ⟨_,count.symm⟩
end AxisThree53

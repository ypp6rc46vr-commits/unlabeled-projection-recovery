import Check119.Ax53Cost
import Check119.HeptFlat52
set_option maxHeartbeats 1900000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem threeLabels (gh : ∀ i,g i≠h i) (gj : ∀ i,g i≠j i) (hj : ∀ i,h i≠j i) :
    count (L g ⊓ L h ⊓ L j) ≤ 2 := by
  let J := L g ⊓ L h ⊓ L j
  let f := fun i : Fin 7 => fun x : J => x.val.1 i
  let D := univ.image f
  have b : count J ≤ D.card := HeptFlat52.image_size J g (inf_le_left.trans inf_le_left)
  have lab (i) (p : Perm 6) (l : J ≤ L p) : f (g.symm (p i))=f i := by
    funext x
    change x.val.1 (g.symm (p i))=x.val.1 i
    rw [(graph _ _).mp x.property.1.1,Equiv.apply_symm_apply,(graph _ _).mp (l x.property)]
  have h0 : (∑ _a ∈ D,3) ≤ ∑ a ∈ D,(univ.filter fun i => f i=a).card := by
    apply sum_le_sum
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    have sub : ({i,g.symm (h i),g.symm (j i)} : Finset _) ⊆ univ.filter fun k => f k=f i := by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases hk with rfl|rfl|rfl
      · rfl
      · exact lab _ _ (inf_le_left.trans inf_le_right)
      exact lab _ _ inf_le_right
    have a1 : i≠g.symm (h i) := fun e => gh i (g.eq_symm_apply.mp e)
    have a2 : i≠g.symm (j i) := fun e => gj i (g.eq_symm_apply.mp e)
    simpa [a1,a2,hj i] using card_le_card sub
  rw [sum_const,smul_eq_mul,←card_eq_sum_card_fiberwise
    (show Set.MapsTo f (univ : Finset (Fin 7)) D from fun i hi => mem_image_of_mem _ hi),
    card_univ,Fintype.card_fin] at h0
  change count J≤2
  omega

theorem axisFee (c : Case v X Y σ) (r : dim X Y=4)
    (a : rank X Y g=1) (b : rank X Y h=1) (ne : line X Y g≠line X Y h)
    (t : rank X Y j=2) (gj : ∀ i,g i≠j i) (hj : ∀ i,h i≠j i) :
    let p := count (L g ⊓ L h ⊓ L j)
    p ≤ 2 ∧ (∑ i,rank X Y (σ i)) < 4*d+(if p=2 then 5 else 2) := by
  intro p
  have small : p≤2 := threeLabels (c.separated a b ne) gj hj
  have pos : 1≤p := base_dim.ge.trans (mono (le_inf (le_inf (base_L g) (base_L h)) (base_L j)))
  obtain ⟨_,join,jk,eq⟩ := fourAxis c r a b ne
  have kh : K X Y ≤ L g ⊔ L h := eq.ge.trans (sup_le_sup inf_le_right inf_le_right)
  have dc : count (dual X Y j)=5 := by have := count_dual X Y j;omega
  have dk : count (K X Y)=9 := by
    have : dim X Y + count (K X Y)=13 := dimK X Y c.cx
    omega
  have left : count (L g ⊓ dual X Y j) ≤ 3 := by
    have z := mono (show L g ⊓ dual X Y j ≤ L g ⊓ L j from inf_le_inf le_rfl inf_le_right)
    have : 2*count (L g ⊓ L j) ≤ 7 := (P50Perm.disjoint_formula g j gj).1
    omega
  have right : count (L h ⊓ dual X Y j) ≤ 3 := by
    have z := mono (show L h ⊓ dual X Y j ≤ L h ⊓ L j from inf_le_inf le_rfl inf_le_right)
    have : 2*count (L h ⊓ L j) ≤ 7 := (P50Perm.disjoint_formula h j hj).1
    omega
  have size : count ((L g ⊔ L h) ⊓ L j)=4+p := by
    have := midSum (L g ⊔ L h) (L j)
    have : count (L g ⊔ L h ⊔ L j) + p=14 := HeptTri52.orth g h j
    have : count (L j)=7 := dimL _
    omega
  obtain ⟨E,z⟩ := Q122.rational_field
  obtain ⟨F,_,u,f⟩ := ((L_gen E g).inf (L_gen E h) |>.inf (L_gen E j)).grow
    (((L_gen E g).sup (L_gen E h)).inf (L_gen E j))
    (show L g ⊓ L h ⊓ L j ≤ dual X Y j from inf_le_inf jk le_rfl)
    (inf_le_inf kh le_rfl) z
  let s := (5-p)*(4+p-5)
  have uf : trdeg ℚ F ≤ (s : Cardinal) := by
    change _ ≤ ((0+(count (dual X Y j)-p)*(count ((L g ⊔ L h) ⊓ L j)-count (dual X Y j)):ℕ):Cardinal) at u
    rwa [zero_add,dc,size] at u
  obtain ⟨M,lm,um,y⟩ := axisGrow (L_gen F g) (L_gen F h) f (dimL _) (dimL _) dc dk
    (axisDim a) (axisDim b) join inf_le_left kh right uf
  obtain ⟨N,ln,un,x⟩ := axisGrow (L_gen M h) (L_gen M g) (f.mono lm) (dimL _) (dimL _) dc dk
    (axisDim b) (axisDim a) (by rwa [sup_comm]) inf_le_left (by rwa [sup_comm]) left um
  have gen : Gen N (K X Y) := eq ▸ (show Gen N (dual X Y g ⊔ dual X Y h) from (y.mono ln).sup x)
  have bill := transfer (t:=s+1+1) c gen un
  rw [r,mul_comm d] at bill
  refine ⟨small,?_⟩
  unfold s at bill;interval_cases p <;> norm_num at bill ⊢ <;> omega
end
end Seven53

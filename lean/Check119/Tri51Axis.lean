import Check119.Tri51Dual
import Check119.Solo51
namespace Tri51.Config
open P50 P50Perm F51 Iso51 Small51 Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
    {g : Perm 4}

theorem axis (c : Config v X Y σ) (a : rank X Y g=1) : False := by
  let T := univ.filter fun i => line X Y g ≤ line X Y (σ i)
  let S := Tᶜ
  let f : S ↪ I := Function.Embedding.subtype _
  let l (i : S) := σ (f i)
  have sz : 5 ≤ Fintype.card S := by
    rw [Fintype.card_coe,show S=Tᶜ from rfl,card_compl,c.seven]
    have : T.card ≤ 2 := c.axis_size g
    omega
  have cover (i) (b : rank X Y (σ i)=1) : i ∈ T :=
    mem_filter.mpr ⟨mem_univ _,by by_contra n;exact c.two_axes a b n⟩
  have away (i : S) : ¬line X Y g ≤ line X Y (l i) := fun e =>
    mem_compl.mp i.property (mem_filter.mpr ⟨mem_univ _,e⟩)
  have two (i : S) : rank X Y (l i)=2 := by
    have hi : rank X Y (l i) ≤ 2 := c.small_rank _
    have lo := c.pos (l i)
    by_contra n
    exact mem_compl.mp i.property (cover _ (by change rank X Y (l i)=1;omega))
  have q : count (K X Y ⊓ L g)=4 := by
    have : rank X Y g+count (K X Y ⊓ L g)=5 := count_dual X Y g;omega
  have p := Solo51.bound (K X Y) g l sz (c.edges f)
    (fun i _ e => away i (common_le c.off a e)) c.co c.six (bm X Y) q
    (fun i => c.eight (i:=f i) (two i)) (fun i => other (away i))
    (fun i j k ij ik jk => c.full (f i) (f j) (f k)
      (fun e => ij (f.injective e)) (fun e => ik (f.injective e)) (fun e => jk (f.injective e)))
  apply c.impossible (t:=3) p
  have t : (univ.filter fun i => rank X Y (σ i)=1).card ≤ T.card :=
    card_le_card (fun i hi => cover i (mem_filter.mp hi).2)
  have : T.card ≤ 2 := c.axis_size g
  omega
end Tri51.Config

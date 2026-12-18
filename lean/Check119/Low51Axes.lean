import Check119.Low51Double
set_option maxHeartbeats 1800000
namespace Low51
open P50 F51 Module Submodule Finset P50Perm
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem two_axes (c : Config v X Y σ) (r : dim X Y=3)
    {g h : Perm 4} (a : rank X Y g=1) (b : rank X Y h=1) (ne : ¬line X Y g ≤ line X Y h) :
    False := by
  obtain ⟨j,e,_⟩ := axis_pair c a ne (.inl ⟨r,b⟩)
  let R := dual X Y g
  let D := dual X Y h
  have l : R ⊓ D ≤ L g ⊓ L h := inf_le_inf (show R ≤ L g from inf_le_right)
    (show D ≤ L h from inf_le_right)
  have eq := eq_of_le_of_finrank_eq l (j.trans e.symm)
  have left : count R=4 := by unfold R;have := count_dual X Y g;omega
  have right : count D=4 := by unfold D;have := count_dual X Y h;omega
  have hk : count (K X Y)=6 := by have : dim X Y + count (K X Y)=9 := dimK X Y c.cx;omega
  have k : R ⊔ D = K X Y := by
    apply eq_of_le_of_finrank_eq (show R ⊔ D ≤ K X Y from sup_le inf_le_left inf_le_left)
    have z := mm R D
    rw [eq] at z
    change count _ = count _
    omega
  have sub : K X Y ≤ L g ⊔ L h := k.ge.trans (sup_le_sup inf_le_right inf_le_right)
  obtain ⟨i,p,x,y,z⟩ := outside c r a b ne sub
  have w : count (K X Y ⊔ L (σ i))=8 := by
    have k' := mm (K X Y) (L (σ i))
    have t : rank X Y (σ i) + count (K X Y ⊓ L (σ i))=5 := count_dual _ _ _
    have : count (L (σ i))=5 := dimL _
    omega
  have u : count (L g ⊓ L (σ i)) ≤ 2 := (disjoint_five _ _ (fun j m => y (common_le c.off a m))).1
  have v' : count (L h ⊓ L (σ i)) ≤ 2 := (disjoint_five _ _ (fun j m => z (common_le c.off b m))).1
  obtain ⟨E,gen,cost⟩ := double (fun E => L_gen E g) (fun E => L_gen E h) (fun E => L_gen E (σ i))
    (dimL _) (dimL _) (dimL _) left right inf_le_right (eq.ge.trans inf_le_left) e inf_le_right
    (eq.ge.trans inf_le_right) k w (fun le => x (contra_graph le)) x u v' (sup_le inf_le_right (L_le _))
  have q := transfer (t:=2) c gen cost
  rw [r] at q
  have t := Q122.cost_lb (fun j => rank X Y (σ j)) 1 (fun j => c.pos _)
  dsimp only at t
  have := Low51.rows_three c
  have := c.hd
  have := c.m
  omega

theorem three (c : Config v X Y σ) (hd : d=5) (r : dim X Y=3)
    {g : Perm 4} (a : rank X Y g=1) : False := by
  let p j := rank X Y (σ j)
  let S := univ.filter fun i => line X Y g ≤ line X Y (σ i)
  have cap : S.card ≤ d-1 := Low51.axis_cap c _ _ (fun _ hi => (mem_filter.mp hi).2)
  have away (i) (hi : i ∉ S) : ¬line X Y g ≤ line X Y (σ i) :=
    fun l => hi (mem_filter.mpr ⟨mem_univ _,l⟩)
  have two (i) (hi : i ∉ S) : 2 ≤ p i :=
    Nat.lt_of_le_of_ne (c.pos _) (fun e => two_axes c r a e.symm (away i hi))
  have lower (k : ℕ) (h : ∀ i,i ∉ S → k ≤ p i) :
      k*Fintype.card I ≤ (∑ i,p i)+S.card*(k-1) := by
    have l (i) : k ≤ p i + (if i ∈ S then k-1 else 0) := by
      have : 1 ≤ p i := c.pos _
      split
      · omega
      · rename_i u;have := h i u;omega
    have m := sum_le_sum (s:=univ) fun i _ => l i
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,
      mul_comm (Fintype.card I)] at m
    exact m
  have mm := c.m
  obtain ⟨i,hi,b⟩ : ∃ i,i ∉ S ∧ p i=2 := by
    by_contra! no
    have l := lower 3 (fun i h => Nat.lt_of_le_of_ne (two i h) (no i h).symm)
    have f := c.cap g
    rw [r,a] at f
    change (∑ i,p i)<d*3+9 at f
    omega
  obtain ⟨pos,le,_,_,_,t⟩ := two_bound c g (σ i)
  have u : count (L g ⊓ L (σ i)) ≤ 2 := (disjoint_five _ _ (fun j m => away i hi (common_le c.off a m))).1
  have h (e j : ℕ) (pos : 1≤j) (le : j≤e) (cap : e≤2) : fee 3 4 3 e j ≤ 7 := by
    have : j ≤ 2 := le.trans cap
    interval_cases j <;> unfold fee cost <;> omega
  have bg : count (dual X Y g)=4 := by have := count_dual X Y g;omega
  have bi : count (dual X Y (σ i))=3 := by have := count_dual X Y (σ i);unfold p at b;omega
  rw [r,bg,bi] at t
  have q : (∑ i,p i) < d*3+7 := t.trans_le (Nat.add_le_add_left (h _ _ pos le u) _)
  have := lower 2 two
  omega
end Low51

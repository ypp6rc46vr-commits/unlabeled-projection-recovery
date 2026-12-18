import Check119.Iso51Perp
import Check119.Low51Main
import Check119.Moment51Main
set_option maxHeartbeats 1500000
namespace Small51
open P50 F51 Iso51 Module Submodule
noncomputable section
variable {A B : Sub} {d : ℕ} {X Y : Side 4 d}

theorem anti (h : A ≤ B) : perp B ≤ perp A := fun _ hx y hy => hx y (h hy)
theorem reverse (A : Sub) : perp (perp A)=A := by
  apply Eq.symm
  apply eq_of_le_of_finrank_eq (show A ≤ perp (perp A) from fun x hx y hy => by
    rw [form_comm];exact hy _ hx)
  change count _=count _
  have := perp_dim A;have := perp_dim (perp A);omega

theorem perp_L (g : Perm 4) : perp (L g)=L g := by
  apply Eq.symm
  apply eq_of_le_of_finrank_eq (show L g ≤ perp (L g) from fun _ a _ b => sub_eq_zero.mpr (Low51.perp a b))
  change count _=count _
  have : count (L g)=5 := dimL g
  have := perp_dim (L g);omega

theorem meet (A B : Sub) : perp (A ⊔ B) = perp A ⊓ perp B := by
  refine le_antisymm (le_inf (anti le_sup_left) (anti le_sup_right)) ?_
  intro x h y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hy
  rw [form_add_right,h.1 _ ha,h.2 _ hb,zero_add]

def M (X Y : Side 4 d) := perp (K X Y)
def Q (X Y : Side 4 d) (g : Perm 4) := M X Y ⊓ L g
theorem bm (X Y : Side 4 d) : base ≤ M X Y := by
  apply (span_singleton_le_iff_mem _ _).mpr
  intro x hx
  have z : mass x=0 := hx.2
  simpa [mass,form,F51.diag] using z
theorem bq (X Y : Side 4 d) (g : Perm 4) : base ≤ Q X Y g := le_inf (bm X Y) (base_L g)

theorem md (cx : ∑ i,X i=0) (Y : Side 4 d) : count (M X Y) = dim X Y+1 := by
  have : dim X Y + count (K X Y)=9 := dimK X Y cx
  have := perp_dim (K X Y)
  unfold M;omega
theorem qd (cx : ∑ i,X i=0) (Y : Side 4 d) (g : Perm 4) :
    count (Q X Y g) + rank X Y g = dim X Y + 1 := by
  have u := perp_dim (K X Y ⊔ L g)
  rw [meet,perp_L] at u
  have h := Low51.mm (K X Y) (L g)
  have : rank X Y g + count (K X Y ⊓ L g)=5 := count_dual X Y g
  have : count (L g)=5 := dimL g
  have : dim X Y + count (K X Y)=9 := dimK X Y cx
  unfold Q M;omega

def coord (X Y : Side 4 d) (j : Fin d) : Dom := (fun a => X a j,fun a => Y a j)
theorem eval (x : Dom) (j : Fin d) : T X Y x j=form x (coord X Y j) := by
  simp [T,comb,form,coord,Finset.sum_apply,sub_eq_add_neg]

theorem iso (cx : ∑ i,X i=0) (cy : ∑ i,Y i=0)
    (m : ∀ i j, (∑ a, X a i * X a j) = ∑ a, Y a i * Y a j) :
    M X Y ≤ perp (M X Y) := by
  unfold M
  rw [reverse]
  have inc (i) : coord X Y i ∈ K X Y := by
    refine ⟨LinearMap.mem_ker.mpr (funext fun j => ?_),LinearMap.mem_ker.mpr ?_⟩
    · rw [eval];exact sub_eq_zero.mpr (m i j)
    have x := congrFun cx i;have y := congrFun cy i
    simp only [Finset.sum_apply,Pi.zero_apply] at x y
    exact sub_eq_zero.mpr (x.trans y.symm)
  intro x hx
  refine ⟨LinearMap.mem_ker.mpr (funext fun j => ?_),LinearMap.mem_ker.mpr ?_⟩
  · rw [eval];exact hx _ (inc j)
  have h := hx F51.diag (base_K cx cy (subset_span (Set.mem_singleton _)))
  simpa [form,F51.diag,mass] using h

variable {I : Type} [Fintype I] {v : I × Fin d → ℝ} {σ : I → Perm 4}
theorem isotropic (c : Low51.Config v X Y σ) (hd : d=4) : M X Y ≤ perp (M X Y) :=
  iso c.cx c.cy (Moment51.rows v c.alg (.inr hd) c.m X Y σ c.z)
theorem charge {E : FieldQ} {t : ℕ} (c : Low51.Config v X Y σ) (g : Gen E (M X Y))
    (le : Algebra.trdeg ℚ E ≤ (t:Cardinal)) : (∑ i,rank X Y (σ i)) < d*dim X Y + t := by
  have k := perp_gen g
  unfold M at k
  rw [reverse] at k
  exact Low51.transfer c k le
end
end Small51

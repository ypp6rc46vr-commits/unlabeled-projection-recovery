import Check119.Tri51Select
set_option maxHeartbeats 1300000
namespace Tri51
open P50 F51 Iso51 Small51 Module Submodule
noncomputable section
variable {A B C D : Sub}
theorem join_five (a : count A=5) (d : count D=4) (da : D ≤ A) {x : Dom} (hx : x ∈ A) (n : x ∉ D) :
    D ⊔ span ℝ {x} = A := by
  have lt : D < D ⊔ span ℝ {x} := lt_of_le_not_ge le_sup_left (fun e => n ((span_singleton_le_iff_mem _ _).mp (le_sup_right.trans e)))
  have k : count D < count (D ⊔ span ℝ {x}) := finrank_lt_finrank_of_lt lt
  exact eq_of_le_of_finrank_le (sup_le da ((span_singleton_le_iff_mem _ _).mpr hx))
    (show count A ≤ count _ by omega)

theorem at_most (a : count A=5) (b : count B=5) (d : count D=4)
    (aa : perp A=A) (bb : perp B=B) (cc : perp C=C) (da : D≤A) (db : D≤B) (dc : D≤C)
    (ab : A≠B) : C=A ∨ C=B := by
  have cd : count C=5 := by have h := perp_dim C;rw [cc] at h;omega
  have w : C ≤ A ⊔ B := by
    have lt : count A < count (A ⊔ B) := finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le_sup_left (fun e => ab (eq_of_le_of_finrank_eq (le_sup_right.trans e) (b.trans a.symm)).symm))
    have eq := eq_of_le_of_finrank_le (sup_le (aa.ge.trans (anti da)) (bb.ge.trans (anti db)))
      (show count (perp D) ≤ count (A ⊔ B) by have := perp_dim D;omega)
    exact (cc.ge.trans (anti dc)).trans eq.ge
  obtain ⟨x,hx,no⟩ : ∃ x ∈ C,x ∉ D := by
    by_contra! u
    have := mono (show C ≤ D from fun _ h => u _ h)
    omega
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp (w hx)
  by_cases t : y ∈ D
  · right
    rw [←join_five cd d dc hx no,←join_five b d db (B.add_mem (db t) hz) no]
  left
  have k : form (y+z) y=0 := by
    have l := (mem_perp.mp (cc.ge hx)) _ hx
    rw [form_add_right,form_add_left,form_add_left,form_comm y z] at l
    rw [form_add_left]
    linarith only [l,mem_perp.mp (aa.ge hy) _ hy,mem_perp.mp (bb.ge hz) _ hz]
  have m : y+z ∈ A := by
    have e := join_five a d da hy t
    apply aa.le
    rw [←e,meet]
    refine ⟨anti dc (cc.ge hx),?_⟩
    intro u hu
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hu
    rw [form_smul_right,k,mul_zero]
  rw [←join_five cd d dc hx no,←join_five a d da m no]

variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
def O (X Y : Side 4 d) (g : Perm 4) := M X Y ⊔ dual X Y g

namespace Config
theorem five (c : Config v X Y σ) (g : Perm 4) : count (O X Y g)=5 := by
  have e : M X Y ⊓ dual X Y g = Q X Y g := by
    unfold dual Q;rw [←inf_assoc,inf_eq_left.mpr (show M X Y ≤ K X Y from c.co)]
  have w := Low51.mm (M X Y) (dual X Y g)
  rw [e,c.four] at w
  have := qd c.cx Y g
  have := c.rank3
  have := count_dual X Y g
  unfold O;omega

theorem self (c : Config v X Y σ) (g : Perm 4) : perp (O X Y g) = O X Y g := by
  have sub : O X Y g ≤ perp (O X Y g) := by
    unfold O
    rw [meet]
    refine le_inf ?_ (sup_le (anti (show dual X Y g ≤ K X Y from inf_le_left)) ?_)
    · rw [M,reverse];exact sup_le c.co inf_le_left
    exact (show dual X Y g ≤ L g from inf_le_right).trans ((perp_L g).ge.trans (anti inf_le_right))
  exact (eq_of_le_of_finrank_le sub (show count _ ≤ count _ by have := perp_dim (O X Y g);have := c.five g;omega)).symm

theorem intersection (c : Config v X Y σ) (g : Perm 4) : O X Y g ⊓ L g = dual X Y g :=
  le_antisymm (inf_le_inf (sup_le c.co inf_le_left) le_rfl) (le_inf le_sup_right inf_le_right)
end Config
end
end Tri51

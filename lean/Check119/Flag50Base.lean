import Check119.P50Core
namespace Flag50
open Module Submodule Set
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
abbrev S (V : Type) [AddCommGroup V] [Module ℝ V] := Submodule ℝ V
def dim (A : S V) : ℝ := finrank ℝ A
theorem mono : Monotone (dim (V:=V)) := by
  intro A B h
  unfold dim
  exact_mod_cast finrank_mono h
theorem step {A B : S V} (h : A < B) : dim A + 1 ≤ dim B := by
  unfold dim
  exact_mod_cast (show finrank ℝ A + 1 ≤ finrank ℝ B from finrank_lt_finrank_of_lt h)
theorem moddim (A B : S V) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  unfold dim
  exact_mod_cast finrank_sup_add_finrank_inf_eq A B

structure Data (V : Type) [AddCommGroup V] [Module ℝ V] where
  f : S V → ℝ
  fin : (range f).Finite
  inc : Monotone f
  zero : f ⊥ = 0
  sup : ∀ A B, f A + f B ≤ f (A ⊓ B) + f (A ⊔ B)
  good : S V → Prop
  bot : good ⊥
  cut : ∀ W, ∃ H, H ≤ W ∧ good H ∧ f H = f W ∧ ∀ A, good A → A ≤ W → A ≤ H
variable (c : Data V)
theorem max_pair (P : S V → Prop) (ex : ∃ W,P W) (g : ℝ → ℝ → ℝ) :
    ∃ H,P H ∧ ∀ W,P W → g (c.f W) (dim W) ≤ g (c.f H) (dim H) := by
  classical
  let T := (fun A : S V => (c.f A,finrank ℝ A)) '' {A|P A}
  have t : T.Finite := by
    apply (c.fin.prod (finite_Iic (finrank ℝ V))).subset
    rintro _ ⟨A,_,rfl⟩
    exact ⟨mem_range_self _,finrank_le A⟩
  obtain ⟨W,h⟩ := ex
  have m : (c.f W,finrank ℝ W) ∈ t.toFinset := t.mem_toFinset.mpr ⟨W,h,rfl⟩
  obtain ⟨p,mp,mx⟩ := t.toFinset.exists_max_image (fun x => g x.1 x.2) ⟨_,m⟩
  obtain ⟨H,hH,rfl⟩ := t.mem_toFinset.mp mp
  exact ⟨H,hH,fun U hU => mx (c.f U,finrank ℝ U) (t.mem_toFinset.mpr ⟨U,hU,rfl⟩)⟩

def Cap (A : S V) (r : ℝ) := ∀ W : S V,A ≤ W → c.f W - c.f A ≤ r * (dim W - dim A)

theorem slope {A : S V} (a : c.good A) (lo : c.f A < c.f ⊤) :
    ∃ (H : S V) (r : ℝ), A < H ∧ c.good H ∧ 0 < r ∧ Cap c A r ∧
      c.f H - c.f A = r * (dim H - dim A) ∧ Cap c H r := by
  have e : A < ⊤ := lt_of_le_of_ne le_top (fun z => lo.ne (congrArg c.f z))
  obtain ⟨H,h,mx⟩ := max_pair c (A < ·) ⟨_,e⟩ (fun x y => (x - c.f A)/(y - dim A))
  let r := (c.f H - c.f A)/(dim H - dim A)
  have pos : 0 < r := lt_of_lt_of_le (div_pos (sub_pos.mpr lo) (by linarith [step e])) (mx _ e)
  have cap : Cap c A r := by
    intro W aw
    rcases aw.eq_or_lt with rfl|t
    · simp
    exact (div_le_iff₀ (by linarith [step t] : 0 < dim W - dim A)).mp (mx W t)
  have eq : c.f H - c.f A = r * (dim H - dim A) := by
    exact (div_mul_cancel₀ _ (by linarith [step h] : dim H - dim A ≠ 0)).symm
  obtain ⟨K,kh,k,fk,small⟩ := c.cut H
  have ke : K = H := by
    by_contra ne
    have t := cap K (small _ a h.le)
    have z := mul_lt_mul_of_pos_left (show dim K - dim A < dim H - dim A by
      linarith [step (lt_of_le_of_ne kh ne)]) pos
    linarith
  refine ⟨H,r,h,ke ▸ k,pos,cap,eq,?_⟩
  intro W hw
  linarith [cap W (h.le.trans hw)]
end
end Flag50

import Check119.Q122CubeRank
namespace Cube122
noncomputable section
open Finset Equiv Module
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {X Y : S → E} {u v w : E} {s t r : Perm S}

def points (X Y : S → E) (i : Bool × S) := if i.1 then Y i.2 else X i.2

theorem Match.moves (su : Match X Y s u) : Moves (points X Y) u := by
  rintro ⟨b,i⟩
  cases b
  · obtain ⟨a,ha,e⟩ := su i
    exact ⟨(true,s i),a,ha,e⟩
  obtain ⟨a,ha,e⟩ := su (s.symm i)
  rw [Equiv.apply_symm_apply] at e
  exact ⟨(false,s.symm i),-a,neg_ne_zero.mpr ha,by simp [points,neg_smul,←e]⟩

theorem oneRow (ax : Axes u v w) (off : ∀ i j,X i≠Y j) (su : Match X Y s u)
    (tv : Match X Y t v) (rw₀ : Match X Y r w) (f : E →ₗ[ℝ] ℝ)
    (σ : Perm S) (h : ∀ i,f (X i)=f (Y (σ i))) :
    f u=0 ∨ f v=0 ∨ f w=0 := by
  apply row ax su.moves tv.moves rw₀.moves (by simp [S]) f
  rintro ⟨b,i⟩
  cases b
  · exact ⟨(true,σ i),(off i (σ i)).symm,(h i).symm⟩
  exact ⟨(false,σ.symm i),off (σ.symm i) i,by simpa [points] using h (σ.symm i)⟩

def line (X Y : S → E) (s : Perm S) := Submodule.span ℝ (Set.range fun i => Y (s i)-X i)
def lead (X Y : S → E) (s : Perm S) := Y (s 0)-X 0
omit [Module ℝ E] in
theorem lead_ne (off : ∀ i j,X i≠Y j) (s : Perm S) : lead X Y s ≠ 0 :=
  sub_ne_zero.mpr ((off _ _).symm)

theorem span_eq [FiniteDimensional ℝ E] (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) :
    Submodule.span ℝ {lead X Y s}=line X Y s := by
  have sub : Submodule.span ℝ {lead X Y s} ≤ line X Y s := by
    apply Submodule.span_le.mpr
    rintro _ (rfl : _=lead X Y s)
    exact Submodule.subset_span (Set.mem_range_self (f:=fun i => Y (s i)-X i) 0)
  exact Submodule.eq_of_le_of_finrank_eq sub ((finrank_span_singleton (lead_ne off s)).trans hs.symm)

theorem hasMatch [FiniteDimensional ℝ E] (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) : Match X Y s (lead X Y s) := by
  intro i
  have mem : Y (s i)-X i ∈ line X Y s :=
    Submodule.subset_span (Set.mem_range_self (f:=fun i => Y (s i)-X i) i)
  rw [←span_eq off hs,Submodule.mem_span_singleton] at mem
  obtain ⟨a,ha⟩ := mem
  refine ⟨a,?_,ha.symm⟩
  rintro rfl
  rw [zero_smul,eq_comm,sub_eq_zero] at ha
  exact off i _ ha.symm

theorem diff [FiniteDimensional ℝ E] (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) (ht : finrank ℝ (line X Y t)=1)
    (ne : line X Y s ≠ line X Y t) : Different (lead X Y s) (lead X Y t) := by
  intro a ha
  apply ne
  apply Submodule.eq_of_le_of_finrank_eq _ (hs.trans ht.symm)
  rw [←span_eq off hs,←span_eq off ht,ha]
  apply Submodule.span_le.mpr
  rintro _ (rfl : _=a • lead X Y t)
  exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩
end
end Cube122
#print axioms Cube122.oneRow
#print axioms Cube122.hasMatch
#print axioms Cube122.diff

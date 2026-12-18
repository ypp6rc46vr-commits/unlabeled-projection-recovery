import Check119.Mid53Block
import Check119.Mid53Triple
import Check119.Mid53Grid
set_option maxHeartbeats 1600000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem Fbound (k : count (K X Y)=7) (a : G X Y h ≤ H) (hw : count H=11)
    (b : rank X Y h=2) (t : rank X Y j=2) (u : count (H ⊔ G X Y j)=12) :
    count (F H (G X Y h) (G X Y j))≤10 ∧
    (10 ≤ count (F H (G X Y h) (G X Y j)) → G X Y h ⊓ G X Y j=K X Y) := by
  have e := Fcount H _ _ a (gdim k b) (gdim k t) hw u
  have s := le_inf (kg X Y h) (kg X Y j)
  have l := mono s
  exact ⟨by omega,fun _ => (eq_of_le_of_finrank_le s
    (show count (G X Y h ⊓ G X Y j) ≤ count (K X Y) by omega)).symm⟩

theorem Favoid (off : ∀ i j,X i≠Y j) (e : G X Y h ⊓ G X Y j=K X Y) (i : Fin 7) : j i ≠ h i := by
  intro t
  apply arrow_ne off j i
  rw [←e]
  refine ⟨lg X Y h ?_,lg X Y j (arrow_in _ _)⟩
  rw [show arrow j i=arrow h i by simp [arrow,t]]
  exact arrow_in _ _

theorem project (c : Case v X Y σ) (r : dim X Y=6)
    (gh : H=L g ⊔ L h) (sup : H=G X Y g ⊔ G X Y h) (hw : count H=11)
    (ag : rank X Y g=2) (ah : rank X Y h=2)
    (aj : rank X Y j=2) (al : rank X Y l=2)
    (u : count (H ⊔ G X Y j)=12) (w : count (H ⊔ G X Y l)=12) :
    count (F H (G X Y h) (G X Y j) ⊔ F H (G X Y h) (G X Y l)) ≤ 10 := by
  have a : G X Y h ≤ H := le_sup_right.trans sup.ge
  have a' : G X Y g ≤ H := le_sup_left.trans sup.ge
  by_cases eq : H ⊔ G X Y j=H ⊔ G X Y l
  case neg => exact Fdistinct a hw u w eq (c.forbid r ah aj al)
  have k := midSize c.cx r
  have n := gdim k ah
  obtain ⟨bj,ej⟩ := Fbound k a hw ah aj u
  obtain ⟨bl,el⟩ := Fbound k a hw ah al w
  by_cases tj : 10 ≤ count (F H (G X Y h) (G X Y j))
  case neg =>
    have e := eq_of_le_of_finrank_le (Fbase a (G X Y j))
      (show count (F H (G X Y h) (G X Y j))≤count (G X Y h) by omega)
    rw [←e,sup_eq_right.mpr (Fbase a _)]
    exact bl
  by_cases tl : 10 ≤ count (F H (G X Y h) (G X Y l))
  case neg =>
    have e := eq_of_le_of_finrank_le (Fbase a (G X Y l))
      (show count (F H (G X Y h) (G X Y l))≤count (G X Y h) by omega)
    rw [←e,sup_eq_left.mpr (Fbase a _)]
    exact bj
  have kh := (kg _ _ h).trans a
  have s : H ⊔ G X Y j=L g ⊔ L h ⊔ L j := by
    rw [G,←sup_assoc,sup_eq_left.mpr kh,gh]
  have sub : L l ≤ L g ⊔ L h ⊔ L j := (lg X Y l).trans (le_sup_right.trans (eq.ge.trans s.le))
  obtain ⟨B,⟨i,hi⟩,b,f,m,o⟩ := simultaneous (by rw [←s,u]) sub
  apply Fsame a n bj bl
  have q := lg X Y g (arrow_in g i)
  refine ⟨arrow g i,⟨(sup_le_sup (lg X Y h) (lg X Y j)) (orbit_link B b m
    (fun x _ => Favoid c.off (ej tj) x) i hi (f i hi)),a' q⟩,
    ⟨(sup_le_sup (lg X Y h) (lg X Y l)) (orbit_link B b o (fun x _ => Favoid c.off (el tl) x)
    i hi (f i hi)),a' q⟩,?_⟩
  intro z
  have y := midSum (G X Y g) (G X Y h)
  rw [←sup,hw,n,gdim k ag] at y
  have e := eq_of_le_of_finrank_le (le_inf (kg X Y g) (kg X Y h))
    (show count (G X Y g ⊓ G X Y h) ≤ count (K X Y) by omega)
  exact arrow_ne c.off g i (e.ge ⟨q,z⟩)
end
end Seven53

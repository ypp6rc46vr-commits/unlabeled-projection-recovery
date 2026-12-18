import Check119.Spin51Price
set_option maxHeartbeats 1200000
namespace Spin51
noncomputable section
open F51 P50 Module Submodule Iso51 Small51
variable {O A B C H J : F51.Sub} {n : ℕ}


theorem outside (ho : H ≤ O) (co : C ≤ O) (hc : ¬ C ≤ H)
    (dim : count H + 1=count O) : H ⊔ C = O := by
  have lt : H < H ⊔ C := lt_iff_le_not_ge.mpr ⟨le_sup_left,fun e => hc (le_sup_right.trans e)⟩
  have step : count H < count (H ⊔ C) := finrank_lt_finrank_of_lt lt
  exact eq_of_le_of_finrank_le (sup_le ho co) (show count O ≤ count _ by omega)

theorem cut {g : P50.Perm 4} (cl : C ≤ L g) (total : H ⊔ C=O) (S : Sec)
    (k : Knows S H H) : Knows S (H ⊓ C) O := by
  refine extendR (fun x a y b => k x a.1 y b) ?_ total.ge
  intro x hx y hy
  rw [flat (cl hx.2) (cl hy)]
  exact S.zero_mem

theorem twoCuts {g h : P50.Perm 4} (iso : O ≤ perp O) (ho : H ≤ O)
    (al : A ≤ L g) (bl : B ≤ L h) (a : H ⊔ A=O) (b : H ⊔ B=O)
    (S : Sec) (k : Knows S H H) : Knows S ((H ⊓ A) ⊔ (H ⊓ B)) O := by
  have ar : H ⊓ A ≤ O := inf_le_left.trans ho
  have br : H ⊓ B ≤ O := inf_le_left.trans ho
  exact turn iso le_rfl (sup_le ar br) (extendR (turn iso ar le_rfl (cut al a S k))
    (turn iso br le_rfl (cut bl b S k)) le_rfl)

theorem insideOne {g h : P50.Perm 4} (iso : H ≤ perp H) (al : A ≤ L g)
    (bl : B ≤ L h) (a : count A=3) (b : count B=3) (dim : count H=4)
    (sum : A ⊔ B=H) : Budget H 1 := by
  have v := plus A B
  rw [sum] at v
  have t := extendBudget iso (show A ≤ H by rw [←sum];exact le_sup_left) (by omega)
    inf_le_left (cut bl sum) (free al)
  rw [a,show count (A ⊓ B)=2 by omega] at t
  exact t

theorem insideTwo {g : P50.Perm 4} (iso : H ≤ perp H) (al : A ≤ L g) (ba : base ≤ A)
    (ah : A ≤ H) (a : count A=3) (dim : count H=4) : Budget H 2 := by
  have t := extendBudget iso ah (by omega) ba (fun S _ _ x _ y => by
    rw [jet_base iso (ba.trans ah) x y];exact S.zero_mem) (free al)
  rw [a,show count base=1 from base_dim] at t
  exact t

theorem oneMore {g : P50.Perm 4} (iso : O ≤ perp O) (ho : H ≤ O)
    (cl : C ≤ L g) (co : C ≤ O) (cn : ¬ C ≤ H) (c : count C=3)
    (dim : count H=4) (size : count O=5) (b : Budget H n) : Budget O (n+2) := by
  have t := outside ho co cn (by omega)
  have u := plus H C
  rw [t] at u
  have s := extendBudget iso ho (by omega) inf_le_left (cut cl t) b
  rw [dim,show count (H ⊓ C)=2 by omega] at s
  exact s

theorem twoMore {g h : P50.Perm 4} (iso : O ≤ perp O) (ho : H ≤ O)
    (al : A ≤ L g) (bl : B ≤ L h) (ao : A ≤ O) (bo : B ≤ O)
    (an : ¬ A ≤ H) (bn : ¬ B ≤ H) (a : count A=3) (b : count B=3)
    (distinct : H ⊓ A ≠ H ⊓ B) (dim : count H=4) (size : count O=5)
    (s : Budget H n) : Budget O (n+1) := by
  have u := outside ho ao an (by omega)
  have v := outside ho bo bn (by omega)
  have p := plus H A
  have q := plus H B
  rw [u] at p
  rw [v] at q
  have z : H ⊓ A < (H ⊓ A) ⊔ (H ⊓ B) := by
    refine lt_iff_le_not_ge.mpr ⟨le_sup_left,fun e => distinct (Eq.symm ?_)⟩
    exact eq_of_le_of_finrank_eq (le_sup_right.trans e) (show count _=count _ by omega)
  have small : count (H ⊓ A) < count ((H ⊓ A) ⊔ (H ⊓ B)) := finrank_lt_finrank_of_lt z
  obtain ⟨S,f,r,k⟩ := extendBudget iso ho (by omega) (sup_le inf_le_left inf_le_left)
    (twoCuts iso ho al bl u v) s
  exact ⟨S,f,by omega,k⟩

end
end Spin51
#print axioms Spin51.outside
#print axioms Spin51.cut
#print axioms Spin51.twoCuts
#print axioms Spin51.insideOne
#print axioms Spin51.insideTwo
#print axioms Spin51.oneMore
#print axioms Spin51.twoMore

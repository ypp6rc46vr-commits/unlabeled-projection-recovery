import Check119.Direct52Budget
import Check119.Flag50Model
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}

variable {I : Type} {n : ℕ}

noncomputable def plane (X Y : Fin n → Vec d) (g : Equiv.Perm (Fin n)) : Space d :=
  span ℝ (Set.range fun i => X i-Y (g i))

structure Config (v : I × Fin d → ℝ) (X Y : Fin n → Vec d)
    (g : Fin q → Equiv.Perm (Fin n)) : Prop where
  off : ∀ i j,X i≠Y j
  agree : Flag50.Match v X Y
  two : ∀ j,finrank ℝ (plane X Y (g j))=2
  full : finrank ℝ (⨆ j,plane X Y (g j) : Space d)=2*q
  covers : ∀ i k, X i-Y k ∈ ⨆ j,plane X Y (g j)

def Admits (q : ℕ) (v : I × Fin d → ℝ) :=
  ∃ n : ℕ,0<n ∧ 2*n<2^(q+1) ∧ ∃ (X Y : Fin n → Vec d) (g : Fin q → Equiv.Perm (Fin n)), Config v X Y g

end Direct52

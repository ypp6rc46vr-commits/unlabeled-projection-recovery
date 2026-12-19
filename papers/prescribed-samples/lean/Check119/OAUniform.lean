import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Basic

open Finset
namespace OAUniform119
variable {I U Z Q R D : Type}

def row [DecidableEq Q] [Add D] (code : U → I → Q) (b : I → Q)
    (mask : Z → I → D) (F : Z → R → D) (slot : U → I → R) (φ : I → Q → D)
    (u : U) (z : Z) (i : I) : D :=
  mask z i + if code u i = b i then F z (slot u i) else φ i (code u i)

def Balanced [Fintype Q] [DecidableEq Q] [DecidableEq D] (b : I → Q) (φ : I → Q → D) :=
  ∀ i d e, (univ.filter (fun q => q ≠ b i ∧ φ i q = d)).card =
    (univ.filter (fun q => q ≠ b i ∧ φ i q = e)).card
end OAUniform119

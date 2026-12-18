import Check119.M122JacLinear
noncomputable section
namespace M122Jac
open Polynomial Module Finset TrivSqZeroExt
variable {K : Type} [Field K] {e : Grid ℕ}
abbrev Jet (K : Type) [Field K] := TrivSqZeroExt K[X] K[X]
def jet (x y : K[X]) : Jet K := (x,y)
def entry (a : K) (h : Idx → K[X]) := C a * ∏ j,h j
def rest (a : K) (h : Idx → K[X]) (j : Idx) :=
  entry a h * (C a * ∏ k, if k=j then 1 else h k)
def vary (a u : K) (h q : Idx → K[X]) : Jet K :=
  jet (C a) (C (a*u)) * ∏ j, jet (h j) (q j)
theorem rest_mul (a : K) (h : Idx → K[X]) (j : Idx) :
    rest a h j * h j = (entry a h)^2 := by
  fin_cases j <;> simp [rest,entry,Idx,Fin.prod_univ_succ] <;> ring

theorem jet_sq (a u : K) (h q : Idx → K[X]) :
    (vary a u h q)^2 = jet ((entry a h)^2) ((2:K) •
      (u • (entry a h)^2 + ∑ j, rest a h j * q j)) := by
  apply TrivSqZeroExt.ext
  · simp [vary,jet,entry,Idx,Fin.prod_univ_succ,sq]
  · simp [vary,jet,entry,rest,Idx,Fin.prod_univ_succ,Fin.sum_univ_succ,sq,
      ← Polynomial.C_mul',map_ofNat]
    ring

def rows (a : Idx → K) (h : Grid K[X]) := fun i => (entry (a i) (h i))^2
def flip (h : Grid K[X]) := fun i j => h j i
def H (a b : Idx → K) (h : Grid K[X]) : Grid K[X] :=
  fun i j => rest (a i) (h i) j - rest (b j) (flip h j) i

theorem H_diff (a b : Idx → K) (h : Grid K[X]) (i j : Idx) :
    rows a h i - rows b (flip h) j = H a b h i j * h i j := by
  rw [H,sub_mul,rest_mul,show h i j = flip h j i from rfl,rest_mul]
  rfl

def Jac (e : Grid ℕ) (a b : Idx → K) (h : Grid K[X]) :=
  tangent e (rows a h) (rows b (flip h)) (H a b h)

def Gjet (a b : Idx → K) (h : Grid K[X]) (w : Param K e) : Jet K :=
  (∑ i, (vary (a i) (da w.1 i) (h i) (fun j => w.2 i j))^2) -
    ∑ j, (vary (b j) (db w.1 j) (flip h j) (fun i => w.2 i j))^2

theorem jet_identity (a b : Idx → K) (h : Grid K[X]) (w : Param K e) :
    Gjet a b h w = jet ((∑ i, rows a h i) - (∑ j, rows b (flip h) j)) (Jac e a b h w) := by
  apply TrivSqZeroExt.ext
  · simp only [Gjet,jet_sq,jet,rows,TrivSqZeroExt.fst_sum,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mk]
  · simp only [Gjet,jet_sq,jet,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_sum,
      TrivSqZeroExt.snd_mk,Jac,tangent,LinearMap.coe_mk,AddHom.coe_mk,scale,rows,H,sub_mul,
      sum_sub_distrib,sum_add_distrib,←Finset.smul_sum,←smul_sub]
    rw [sum_comm (f := fun j i => rest (b j) (flip h j) i * (w.2 i j : K[X]))]
    congr 1;abel
end M122Jac
#print axioms M122Jac.rest_mul
#print axioms M122Jac.jet_sq
#print axioms M122Jac.H_diff
#print axioms M122Jac.jet_identity

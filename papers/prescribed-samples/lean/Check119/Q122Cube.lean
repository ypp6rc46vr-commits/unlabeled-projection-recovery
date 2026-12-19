import Check119.Q122CubeMatch
import Check119.TriSpark
namespace Cube122
noncomputable section
open Finset Equiv Module Tri119

abbrev Space (d : ℕ) := Fin d → ℝ
def pairing (d : ℕ) : Space d →ₗ[ℝ] Space d →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ

variable {I : Type} [Fintype I] {d : ℕ} {V : I × Fin d → ℝ}
  {X Y : S → Space d} {s t r : Perm S} {σ : I → Perm S}

def pairMap (X Y : S → Space d) : Space d →ₗ[ℝ] (S → ℝ) × (S → ℝ) :=
  (LinearMap.pi fun j => (pairing d).flip (X j)).prod
    (LinearMap.pi fun j => (pairing d).flip (Y j))

theorem fromThree (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) (ht : finrank ℝ (line X Y t)=1)
    (hr : finrank ℝ (line X Y r)=1)
    (st : line X Y s≠line X Y t) (sr : line X Y s≠line X Y r) (tr : line X Y t≠line X Y r) :
    Axes (lead X Y s) (lead X Y t) (lead X Y r) := by
  apply independent (pairing d) (pairMap X Y) rk _
    (hasMatch off hs) (hasMatch off ht) (hasMatch off hr)
    (diff off hs ht st) (diff off hs hr sr) (diff off ht hr tr) cx
  intro z a b
  exact Prod.ext (funext a) (funext b)

theorem threeCover (hd : 2 ≤ d) (sp : Spark V) {u v w : Space d}
    (nu : u ≠ 0) (nv : v ≠ 0) (nw : w ≠ 0)
    (cov : ∀ i,proj V u i=0 ∨ proj V v i=0 ∨ proj V w i=0) :
    Fintype.card I ≤ 3*(d-1) := by
  classical
  let A := fun x : Space d => univ.filter fun i => proj V x i=0
  have cap (x : Space d) (h : x ≠ 0) : (A x).card ≤ d-1 := by
    by_contra! t
    exact h (funext (sp (A x) (by omega) x (fun i hi => (mem_filter.mp hi).2)))
  have sub : (univ : Finset I) ⊆ A u ∪ (A v ∪ A w) := by
    intro i _
    simpa [A] using cov i
  have e := card_le_card sub
  rw [card_univ] at e
  have q := card_union_le (A u) (A v ∪ A w)
  have p := card_union_le (A v) (A w)
  have a := cap _ nu
  have b := cap _ nv
  have c := cap _ nw
  omega

theorem exclude (hd : 2 ≤ d) (m : Fintype.card I = 3*d-2) (sp : Spark V)
    (h : ∀ i a,proj V (X a) i=proj V (Y (σ i a)) i)
    (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) (ht : finrank ℝ (line X Y t)=1)
    (hr : finrank ℝ (line X Y r)=1)
    (st : line X Y s≠line X Y t) (sr : line X Y s≠line X Y r) (tr : line X Y t≠line X Y r) :
    False := by
  have ax := fromThree rk cx off hs ht hr st sr tr
  have cov (i : I) := oneRow ax off (hasMatch off hs) (hasMatch off ht) (hasMatch off hr)
    (pairing d (fun k => V (i,k))) (σ i) (h i)
  have le := threeCover hd sp (lead_ne off s) (lead_ne off t) (lead_ne off r) cov
  omega
end
end Cube122
#print axioms Cube122.independent
#print axioms Cube122.corners
#print axioms Cube122.row
#print axioms Cube122.fromThree
#print axioms Cube122.threeCover
#print axioms Cube122.exclude

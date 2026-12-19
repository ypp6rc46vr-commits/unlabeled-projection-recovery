import Check119.OALevel
import Check119.OASize
import Check119.OADistanceExist
import Check119.OAUniformMain
import Check119.OAFallback

open Finset OADistance119 OALevel119 OASize119 OAUniform119
namespace OAAny119

def Spec {s m n : ℕ} (t : ℕ) (r : Fin s → Fin m → Fin n) : Prop :=
  Function.Injective r ∧ ∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → Fin n,
    n^t * OAUniform119.count (project T r) a = s

theorem change_labels {X D : Type} [Fintype X] [Fintype D] [DecidableEq D]
    {s m t n : ℕ} (g : X → Fin m → D) (hs : Fintype.card X = s)
    (hn : Fintype.card D = n) (hi : Function.Injective g)
    (hu : ∀ T : Finset (Fin m), T.card = t → ∀ a : ↥T → D,
      Fintype.card D ^ t * OAUniform119.count (project T g) a = s) :
    ∃ r : Fin s → Fin m → Fin n, Spec t r ∧ (Far g → Far r) := by
  let x := (Fintype.equivFinOfCardEq hs).symm
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨fun z i => e (g (x z) i), ⟨?_,?_⟩,?_⟩
  · intro u v eq
    exact x.injective (hi (funext fun i => e.injective (congrFun eq i)))
  · intro T hT a
    rw [relabel T (fun z => g (x z)) (fun _ => e)]
    have h : ∀ b : ↥T → D, OAUniform119.count (project T (fun z => g (x z))) b =
        OAUniform119.count (project T g) b := by
      intro b
      apply card_equiv x
      intro z
      simp only [mem_filter,mem_univ,true_and]
      rfl
    rw [h]
    simpa only [hn] using hu T hT (fun i => e.symm (a i))
  · intro hf a b ab
    simpa only [OADistance119.dist,Ne,e.injective.eq_iff] using hf (x a) (x b) (x.injective.ne ab)

theorem main_any (m t n q : ℕ) (ht : 1 ≤ t) (hm : 256*t ≤ m) (hn : 2 ≤ n)
    (primeQ : q.Prime) (hq : 16*m^2 < q*t^2) (hd : n ∣ q-1)
    (cut : (rowCount n q t)^32 < n^(7*m)) :
    ∃ r : Fin (rowCount n q t) → Fin m → Fin n, Spec t r ∧ Far r := by
  classical
  letI : Fact q.Prime := ⟨primeQ⟩
  have he := product_card n hn
  obtain ⟨g,hg⟩ := main_exists (fieldOf n) (ZMod q) ht hm
    (by rwa [ZMod.card]) (by rwa [he]) (by rwa [he,ZMod.card]) (by rwa [he,ZMod.card])
  rw [he,ZMod.card] at hg
  have hs := ((card_image_of_injective univ hg.simple).symm.trans hg.size)
  rw [card_univ] at hs
  obtain ⟨r,hr,hf⟩ := change_labels g hs he hg.simple hg.multiplicity
  exact ⟨r,hr,hf hg.far⟩

theorem small_any (m t n R : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : 2 ≤ n) (hr : m ≤ R*t) :
    ∃ s, 0 < s ∧ s ≤ (OAFallback119.cost R*n)^(2*t) ∧
      ∃ r : Fin s → Fin m → Fin n, Spec t r := by
  classical
  have he := product_card n hn
  obtain ⟨s,pos,_,ub,hu⟩ := OAFallback119.fallback_two (fieldOf n) (distinct n) m t R ht hm hr
  rw [he] at ub
  obtain ⟨r,h,_⟩ := change_labels (fun z : ↥s => z.val) (Fintype.card_coe _) he
    Subtype.val_injective hu
  exact ⟨s.card,card_pos.mpr pos,ub,r,h⟩
end OAAny119

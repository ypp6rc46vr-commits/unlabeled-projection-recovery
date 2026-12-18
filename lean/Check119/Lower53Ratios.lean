import Check119.Lower53Count
set_option maxHeartbeats 1400000
namespace Rainbow53
open Finset P50
abbrev Rows (D : ℕ) := Option (Option (J D))
variable {D : ℕ}
abbrev Table (D : ℕ) := Rows D → Vec (D+1) →ₗ[ℝ] ℝ
def row (x : J D) : Rows D := some (some x)
def Spark (A : Table D) := ∀ B : Finset (Rows D),D+1 ≤ B.card →
    ∀ x,(∀ i ∈ B,A i x=0) → x=0

variable {A : Table D}
theorem row_inj : Function.Injective (@row D) := fun _ _ e => Option.some.inj (Option.some.inj e)

theorem nonzero (p : Spark A) (S : Finset (J D)) (size : S.card=D)
    (x : Vec (D+1)) (nx : x≠0) (z : ∀ j ∈ S,A (row j) x=0)
    (i : Rows D) (outside : i ∉ S.image row) : A i x ≠ 0 := by
  intro e
  apply nx
  apply p (insert i (S.image row)) (by rw [card_insert_of_notMem outside,card_image_of_injective _ row_inj,size])
  intro l hl
  rcases mem_insert.mp hl with rfl|t
  · exact e
  obtain ⟨j,hj,rfl⟩ := mem_image.mp t
  exact z j hj

theorem directions (p : Spark A) :
    ∃ u : Finset (J D) → Vec (D+1),∀ S : Finset (J D),S.card=D →
      A none (u S)=1 ∧ A (some none) (u S)≠0 ∧ ∀ j ∈ S,A (row j) (u S)=0 := by
  have aux (S : Finset (J D)) : ∃ x : Vec (D+1),S.card=D →
      A none x=1 ∧ A (some none) x≠0 ∧ ∀ j ∈ S,A (row j) x=0 := by
    by_cases h : S.card=D
    · obtain ⟨x,nx,z⟩ := Three52.block A (S.image row) (by rw [card_image_of_injective _ row_inj,h];omega)
      have k (j) (hj : j ∈ S) := z (row j) (mem_image_of_mem row hj)
      have v := nonzero p S h x nx k none (by simp [row])
      have w := nonzero p S h x nx k (some none) (by simp [row])
      refine ⟨(A none x)⁻¹ • x,fun _ => ?_⟩
      simp only [map_smul,smul_eq_mul,inv_mul_cancel₀ v,true_and]
      exact ⟨mul_ne_zero (inv_ne_zero v) w,fun j hj => by rw [k j hj,mul_zero]⟩
    exact ⟨0,fun s => (h s).elim⟩
  choose u hu using aux
  exact ⟨u,hu⟩

theorem choose_three [NeZero D] (p : Spark A) :
    ∃ (u : C → Vec (D+1)) (h : C → ℝ),Function.Injective h ∧ (∀ i,h i≠0) ∧
      (∀ i,A none (u i)=1) ∧ (∀ i,A (some none) (u i)=h i) ∧
      ∀ j : J D,∃ i,A (row j) (u i)=0 := by
  obtain ⟨u,t⟩ := directions p
  let h (S) := A (some none) (u S)
  have pr : Proper h := by
    intro S T a b m gap eq
    obtain ⟨v,_,z⟩ := t S a
    obtain ⟨w,_,y⟩ := t T b
    have e : u S = u T := by
      apply sub_eq_zero.mp
      apply p (insert none (insert (some none) ((S ∩ T).image row)))
      · rw [card_insert_of_notMem (by simp [row]),card_insert_of_notMem (by simp [row]),
          card_image_of_injective _ row_inj];omega
      intro i hi
      rw [map_sub,sub_eq_zero]
      rcases mem_insert.mp hi with rfl|o
      · rw [v,w]
      rcases mem_insert.mp o with rfl|o
      · exact eq
      obtain ⟨j,hj,rfl⟩ := mem_image.mp o
      rw [z j (mem_inter.mp hj).1,y j (mem_inter.mp hj).2]
    obtain ⟨j,hj,nj⟩ := gap
    have nz : u T≠0 := by intro l;rw [l,map_zero] at w;norm_num at w
    exact nonzero p T b (u T) nz y (row j) (by simp [row,nj]) (e ▸ z j hj)
  obtain ⟨s,inj⟩ := rainbow pr
  refine ⟨fun i => u (block s i),fun i => h (block s i),inj,fun i => (t _ (size s i)).2.1,
    fun i => (t _ (size s i)).1,fun _ => rfl,?_⟩
  intro j
  obtain ⟨⟨a,i⟩,rfl⟩ := s.surjective j
  exact ⟨a,(t _ (size s a)).2.2 _ ((inside _ _ _ _).mpr rfl)⟩
end Rainbow53

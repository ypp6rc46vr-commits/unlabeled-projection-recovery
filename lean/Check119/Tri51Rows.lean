import Check119.Tri51Base
namespace Tri51.Config
open P50 F51 Iso51 Small51 Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}
theorem rank3 (c : Config v X Y σ) : dim X Y=3 := by
  have h : dim X Y ≤ d := (finrank_le (hull X Y)).trans (by simp [Vec])
  have := c.middle;have := c.hd;omega

theorem seven (c : Config v X Y σ) : Fintype.card I=7 := by rw [c.m,c.hd]
theorem six (c : Config v X Y σ) : count (K X Y)=6 := by
  have : dim X Y + count (K X Y)=9 := dimK X Y c.cx
  have := c.rank3;omega
theorem four (c : Config v X Y σ) : count (M X Y)=4 := by rw [md c.cx,c.rank3]
theorem co (c : Config v X Y σ) : perp (K X Y) ≤ K X Y := by
  have u := iso c.cx c.cy (Moment51.rows v c.alg (.inl c.hd) c.m X Y σ c.z)
  simpa only [M,reverse] using u

theorem small_rank (c : Config v X Y σ) (i) : rank X Y (σ i) ≤ 2 := by
  by_contra! big
  have hd := c.hd;subst d
  have e : line X Y (σ i) = ⊤ := eq_top_of_finrank_eq
    (le_antisymm (finrank_le _) (by simp [Vec];exact big))
  have w := line_zero c i (Pi.single 0 1) (by rw [e];trivial)
  apply c.alg.ne_zero (i,0)
  simpa [Pi.single_apply] using w

theorem eight (c : Config v X Y σ) {i} (e : rank X Y (σ i)=2) :
    count (K X Y ⊔ L (σ i))=8 := by
  have h := Low51.mm (K X Y) (L (σ i))
  have : rank X Y (σ i) + count (K X Y ⊓ L (σ i))=5 := count_dual X Y (σ i)
  have : count (L (σ i))=5 := dimL _
  have := c.six;omega

theorem full (c : Config v X Y σ) (i j k : I) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Q X Y (σ i) ⊔ Q X Y (σ j) ⊔ Q X Y (σ k) = M X Y := by
  have eq (g : Perm 4) : perp (Q X Y g) = K X Y ⊔ L g := by
    have t := meet (K X Y) (L g)
    rw [perp_L] at t
    change perp (perp (K X Y) ⊓ L g) = _
    rw [←t,reverse]
  suffices h : (K X Y ⊔ L (σ i)) ⊓ (K X Y ⊔ L (σ j)) ⊓ (K X Y ⊔ L (σ k)) = K X Y by
    rw [←reverse (Q X Y (σ i) ⊔ _ ⊔ _),meet,meet,eq,eq,eq,h];rfl
  refine le_antisymm ?_ (le_inf (le_inf le_sup_left le_sup_left) le_sup_left)
  intro x h
  have u (l) (hl : x ∈ K X Y ⊔ L (σ l)) : Tri119.proj v (T X Y x) l = 0 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hl
    rw [map_add,LinearMap.mem_ker.mp ha.1,zero_add]
    have t : T X Y b ∈ line X Y (σ l) := by rw [←imageL];exact mem_map_of_mem hb
    simpa only [Tri119.proj,smul_eq_mul,mul_comm] using line_zero c l _ t
  have e := Q122Count.spark_of_independent v c.alg {i,j,k}
    (by rw [c.hd];simp [ij,ik,jk]) (T X Y x) (by
      intro l m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact u _ h.1.1
      · exact u _ h.1.2
      exact u _ h.2)
  exact ⟨LinearMap.mem_ker.mpr (funext e), (show K X Y ⊔ L (σ k) ≤ W from sup_le inf_le_right (L_le _)) h.2⟩

theorem impossible (c : Config v X Y σ) {t : ℕ} (p : Price (K X Y) t)
    (one : (univ.filter fun i => rank X Y (σ i)=1).card + t ≤ 5) : False := by
  obtain ⟨E,g,h⟩ := p
  have z := transfer c g h
  rw [c.rank3] at z
  have hd := c.hd
  have l := Q122.cost_lb (fun i => rank X Y (σ i)) 1 (fun i => c.pos _)
  dsimp only at l
  have := c.seven
  omega
end Tri51.Config

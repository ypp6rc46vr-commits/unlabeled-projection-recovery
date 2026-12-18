import Check119.Q122RectPair
namespace Rect122
noncomputable section
open Cube122 Module Equiv
variable {d : ℕ} {X Y : S → Space d} {s t : Perm S} {u v : Space d}

theorem box (su : Match X Y s u) (tv : Match X Y t v) (sep : Different u v)
    (i j : S) (e : t i=s j) (f : t j=s i) :
    ∃ (C : Space d) (a b : ℝ),a≠0 ∧ b≠0 ∧
      X i=C+a • u+b • v ∧ X j=C-a • u-b • v ∧
      Y (s i)=C-a • u+b • v ∧ Y (s j)=C+a • u-b • v := by
  obtain ⟨a,ha,ai⟩ := su i
  obtain ⟨c,_,cj⟩ := su j
  obtain ⟨b,hb,bi⟩ := tv i
  obtain ⟨l,_,lj⟩ := tv j
  rw [e] at bi
  rw [f] at lj
  have p : (a+c) • u=(b+l) • v := by rw [add_smul,add_smul,←ai,←cj,←bi,←lj];abel
  have ne : a+c=0 := by
    by_contra h
    exact sep ((a+c)⁻¹*(b+l)) (by rw [mul_smul,←p,inv_smul_smul₀ h])
  have sum : Y (s i)-X i+(Y (s j)-X j)=0 := by rw [ai,cj,←add_smul,ne,zero_smul]
  have x : X j=Y (s i)+Y (s j)-X i := by
    calc
      _ = Y (s i)+Y (s j)-X i-(Y (s i)-X i+(Y (s j)-X j)) := by abel
      _ = _ := by rw [sum,sub_zero]
  refine ⟨(1/2:ℝ) • (X i+X j),(-1/2)*a,(-1/2)*b,
    mul_ne_zero (by norm_num) ha,mul_ne_zero (by norm_num) hb,?_⟩
  rw [mul_smul,mul_smul,←ai,←bi,x]
  exact ⟨by module,by module,by module,by module⟩

structure Form (X Y : S → Space d) (s t : Perm S) where
  p : Perm S
  A : Space d
  B : Space d
  C : Space d
  u : ℝ
  v : ℝ
  order : ∀ i,t (p i)=s (p (swap i))
  xs : ∀ i,X (p i)=![C+A+B,C-A-B,-C+u • A+v • B,-C-u • A-v • B] i
  ys : ∀ i,Y (s (p i))=![C-A+B,C+A-B,-C-u • A+v • B,-C+u • A-v • B] i

theorem form (rk : 3 ≤ finrank ℝ (LinearMap.range (pairMap X Y)))
    (cx : ∑ i,X i=0) (off : ∀ i j,X i≠Y j)
    (hs : finrank ℝ (line X Y s)=1) (ht : finrank ℝ (line X Y t)=1)
    (st : line X Y s≠line X Y t) : Nonempty (Form X Y s t) := by
  have su := hasMatch off hs
  have tv := hasMatch off ht
  have sep := diff off hs ht st
  obtain ⟨z,a,hu,hv,n⟩ := varied rk cx su tv
  let g := fun i => pairing d z (X i)
  let τ := t.trans s.symm
  have e (i) : s (τ i)=t i := by simp [τ]
  have h (i) : τ i≠i := by intro q;exact noShared su tv sep i ((congrArg s q).symm.trans (e i))
  have inv (i) : g (τ i)=g i := by
    have q := su.hold _ hu (τ i)
    rw [e,tv.hold _ hv] at q
    exact q.symm
  obtain ⟨p,hp⟩ := arrange h g inv n
  have ord (i) : t (p i)=s (p (swap i)) := by rw [←hp,e]
  obtain ⟨C,x,y,hx,hy,x0,x1,y0,y1⟩ := box su tv sep (p 0) (p 1) (ord 0) (ord 1)
  obtain ⟨D,l,q,_,_,x2,x3,y2,y3⟩ := box su tv sep (p 2) (p 3) (ord 2) (ord 3)
  have sum : ∑ i,X (p i)=0 := (Equiv.sum_comp p X).trans cx
  simp only [S,Fin.sum_univ_succ] at sum
  change X (p 0)+(X (p 1)+(X (p 2)+(X (p 3)+0)))=0 at sum
  rw [x0,x1,x2,x3] at sum
  have dc : D= -C := by
    have r : (2:ℝ) • (D+C)=0 := by rw [←sum];module
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp r).resolve_left (by norm_num))
  subst D
  refine ⟨⟨p,x • lead X Y s,y • lead X Y t,C,l/x,q/y,ord,?_,?_⟩⟩
  · simp only [smul_smul,div_mul_cancel₀ _ hx,div_mul_cancel₀ _ hy]
    intro i
    fin_cases i
    · exact x0
    · exact x1
    · exact x2
    exact x3
  simp only [smul_smul,div_mul_cancel₀ _ hx,div_mul_cancel₀ _ hy]
  intro i
  fin_cases i
  · exact y0
  · exact y1
  · exact y2
  exact y3
end
end Rect122
#print axioms Rect122.box
#print axioms Rect122.form

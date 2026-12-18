import Check119.P50PermCycles
namespace P50Perm
open Finset Equiv

theorem five {a b c d e : Label} (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) (ea : e ≠ a) (eb : e ≠ b)
    (ec : e ≠ c) (ed : e ≠ d) (x : Label) :
    x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e := by
  have k : ({e,d,c,b,a} : Finset Label) = univ := eq_univ_of_card _ (by
    simp [ba,ca,cb,da,db,dc,ea,eb,ec,ed,Label])
  have m : x ∈ ({e,d,c,b,a} : Finset Label) := by rw [k];exact mem_univ _
  simp only [mem_insert,mem_singleton] at m
  rcases m with z|z|z|z|z <;> simp [z]

theorem shared {p q : Row} (pi : Function.Involutive p) (qi : Function.Involutive q)
    {c d : Label} (pc : p c=c) (qc : q d=d)
    (pu : ∀ x, p x=x → x=c) (qu : ∀ x, q x=x → x=d) (dc : d ≠ c)
    (pq : ∃ a, p a=q a) :
    ∃ a b, ∀ r : Row, Function.Involutive r → (∃! x, r x=x) →
      (∃ u, r u=p u) → (∃ v, r v=q v) → r a=b := by
  obtain ⟨a,h⟩ := pq
  let b := p a
  have pa : p a=b := rfl
  have qa : q a=b := h.symm
  have pb : p b=a := pi a
  have qb : q b=a := by rw [←qa,qi]
  have ba : b ≠ a := fun eq => dc ((qu a (qa.trans eq)).symm.trans (pu a eq))
  have ca : c ≠ a := fun eq => ba (by rw [←pa,←eq,pc])
  have cb : c ≠ b := fun eq => ba (by rw [←eq,←pb,←eq,pc])
  have da : d ≠ a := fun eq => ba (by rw [←qa,←eq,qc])
  have db : d ≠ b := fun eq => ba (by rw [←eq,←qb,←eq,qc])
  let e := p d
  have pd : p d=e := rfl
  have pe : p e=d := pi d
  have ea : e ≠ a := fun eq => db (p.injective (pd.trans (eq.trans pb.symm)))
  have eb : e ≠ b := fun eq => da (p.injective (pd.trans (eq.trans pa.symm)))
  have ec : e ≠ c := fun eq => dc (p.injective (pd.trans (eq.trans pc.symm)))
  have ed : e ≠ d := fun eq => dc (pu d eq)
  have cases5 := five ba ca cb da db dc ea eb ec ed
  have qe : q c=e := by
    rcases cases5 (q c) with z|z|z|z|z
    · exact (cb (q.injective (z.trans qb.symm))).elim
    · exact (ca (q.injective (z.trans qa.symm))).elim
    · exact (dc (qu c z).symm).elim
    · exact (dc (q.injective (z.trans qc.symm)).symm).elim
    exact z
  have qec : q e=c := by rw [←qe,qi]
  refine ⟨a,b,?_⟩
  rintro r ri ru ⟨u,hu⟩ ⟨v,hv⟩
  by_contra miss
  have z : r b ≠ a := fun t => miss (by rw [←t,ri])
  have left : r c=c ∨ r e=d := by
    rcases cases5 u with f|f|f|f|f <;> rw [f] at hu
    · exact (miss (hu.trans pa)).elim
    · exact (z (hu.trans pb)).elim
    · exact Or.inl (hu.trans pc)
    · exact Or.inr (by rw [←pd,←hu,ri])
    · exact Or.inr (hu.trans pe)
  have right : r d=d ∨ r e=c := by
    rcases cases5 v with f|f|f|f|f <;> rw [f] at hv
    · exact (miss (hv.trans qa)).elim
    · exact (z (hv.trans qb)).elim
    · exact Or.inr (by rw [←qe,←hv,ri])
    · exact Or.inl (hv.trans qc)
    · exact Or.inr (hv.trans qec)
  rcases left with l|l <;> rcases right with t|t
  · exact dc (ru.unique t l)
  · exact ec (r.injective (t.trans l.symm))
  · exact ed (r.injective (l.trans t.symm))
  · exact dc (l.symm.trans t)

end P50Perm
#print axioms P50Perm.five
#print axioms P50Perm.shared

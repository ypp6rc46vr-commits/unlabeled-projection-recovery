import Check119.TriPair
namespace Tri119
open Finset
variable {I : Type} [DecidableEq I]

theorem prepPairs (s : Finset I) (c : I → Hue) (r : ℕ) (hr : r=0 ∨ r=3)
    (hp : s.card%2 = r%2) (cap : ∀ a,2*freq s c a<s.card) :
    ∃ (n : ℕ) (t : Finset I) (f : I → ℕ), s.card = 2*n+r ∧ t ⊆ s ∧ Paired t c n f ∧
      (r=3 → ∀ a,∃ i ∈ s,i ∉ t ∧ c i=a) := by
  rcases hr with rfl|rfl
  · obtain ⟨f,p⟩ := pairing s c (s.card/2) (by omega) (fun a => by have := cap a;omega)
    exact ⟨_,s,f,by omega,Subset.rfl,p,by simp⟩
  have h := total s c
  have h₀ := cap 0
  have h₁ := cap 1
  have h₂ := cap 2
  obtain ⟨i,hi,ci⟩ := pick (a:=0) (s:=s) (c:=c) (by omega)
  obtain ⟨j,hj,cj⟩ := pick (a:=1) (s:=s) (c:=c) (by omega)
  obtain ⟨k,hk,ck⟩ := pick (a:=2) (s:=s) (c:=c) (by omega)
  have ji : j ≠ i := by intro e;rw [e,ci] at cj;contradiction
  have kj : k ≠ j := by intro e;rw [e,cj] at ck;contradiction
  have ki : k ≠ i := by intro e;rw [e,ci] at ck;contradiction
  have j' := mem_erase.mpr ⟨ji,hj⟩
  have k' := mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,hk⟩⟩
  have e := card_erase_add_one hi
  have b := card_erase_add_one j'
  have d := card_erase_add_one k'
  let t := ((s.erase i).erase j).erase k
  obtain ⟨f,p⟩ := pairing t c ((s.card-3)/2) (by unfold t;omega) (by
    intro a
    have ei := remove hi c a
    have ej := remove j' c a
    have ek := remove k' c a
    rw [ci] at ei
    rw [cj] at ej
    rw [ck] at ek
    unfold t
    fin_cases a <;> simp +decide at ei ej ek ⊢ <;> omega)
  refine ⟨_,t,f,by omega,fun x hx => ?_,p,fun _ a => ?_⟩
  · simp only [t,mem_erase] at hx
    exact hx.2.2.2
  fin_cases a
  · exact ⟨i,hi,by simp [t],ci⟩
  · exact ⟨j,hj,by simp [t],cj⟩
  exact ⟨k,hk,by simp [t],ck⟩

def spike {d : ℕ} (j : ℕ) (k : Fin d) : ℝ := if k.val=j then 1 else 0

theorem evalSpike {d : ℕ} (x : Fin d → V) (j : Fin d) :
    (∑ k, spike j.val k • x k)=x j := by
  simp [spike,← Fin.ext_iff,ite_smul]
omit [DecidableEq I] in
theorem killPair {d : ℕ} {t : Finset I} {c : I → Color} {n : ℕ} {f : I → ℕ}
    (pair : Paired t (fun i => (c i).2) n f) {b : Bool} (col : ∀ i ∈ t,(c i).1=b)
    {x : Fin d → V} {w : ℕ} (eq : ∀ i ∈ t,plane (c i) (∑ k, spike (w+f i) k • x k))
    (j : Fin d) (lo : w ≤ j.val) (hi : j.val < w+n) : x j=0 := by
  obtain ⟨i,ai,l,al,fi,fl,ne⟩ := pair (j.val-w) (by omega)
  have aux (i : I) (im : i ∈ t) (h : f i=j.val-w) : plane (b,(c i).2) (x j) := by
    have a := eq i im
    rw [show w+f i=j.val by omega,evalSpike] at a
    rwa [← col i im, Prod.mk.eta]
  exact funext fun u => funext fun v => same b _ _ ne (x j) (aux i ai fi) (aux l al fl) u v

def endVec {d : ℕ} (w : ℕ) (g : Color) : Fin d → ℝ :=
  if g.1 then
    if g.2=0 then spike w + spike (w+1)
    else if g.2=1 then spike w + spike (w+2)
    else spike (w+1) + spike (w+2)
  else spike (w+g.2.val)

theorem endZero {w d : ℕ} (sz : d=w+3) (x : Fin d → V)
    (eq : ∀ b a, plane (b,a) (∑ k,endVec w (b,a) k • x k))
    (i : Fin d) (lo : w ≤ i.val) : x i=0 := by
  let j : Fin d := ⟨w,by omega⟩
  let l : Fin d := ⟨w+1,by omega⟩
  let m : Fin d := ⟨w+2,by omega⟩
  have ej : (∑ k,spike w k • x k)=x j := evalSpike x j
  have el : (∑ k,spike (w+1) k • x k)=x l := evalSpike x l
  have em : (∑ k,spike (w+2) k • x k)=x m := evalSpike x m
  have a := eq false 0
  have b := eq false 1
  have c := eq false 2
  have u := eq true 0
  have v := eq true 1
  have y := eq true 2
  simp +decide [endVec,Pi.add_apply,add_smul,sum_add_distrib,ej,el,em] at a b c u v y
  obtain ⟨p,q,r⟩ := six (x j) (x l) (x m) a b c u v y
  have h : i=j ∨ i=l ∨ i=m := by simp only [Fin.ext_iff,j,l,m];omega
  rcases h with e|e|e <;> rw [e] <;> assumption
theorem balanced {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (c : I → Color) (h : Fintype.card I = 2*d)
    (cap : ∀ b a, 2*freq (univ.filter (fun i => (c i).1 = b)) (fun i => (c i).2) a <
      (univ.filter (fun i => (c i).1 = b)).card) :
    ∃ v : I → Fin d → ℝ, ∀ x : Fin d → V,
      (∀ i, plane (c i) (∑ k, v i k • x k)) → ∀ k, x k = 0 := by
  let s (b : Bool) := univ.filter (fun i => (c i).1 = b)
  have totalSize : (s false).card+(s true).card=2*d := by
    have q := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset I)) (fun i => (c i).1=false)
    simpa [s,h] using q
  let r := if (s false).card%2=0 then 0 else 3
  have hr : r=0 ∨ r=3 := by unfold r;split <;> simp
  have hp : (s false).card%2=r%2 := by unfold r;split <;> omega
  obtain ⟨n,t,f,en,st,pf,tf⟩ := prepPairs (s false) (fun i => (c i).2) r hr hp (cap false)
  obtain ⟨m,u,g,em,su,pg,ug⟩ := prepPairs (s true) (fun i => (c i).2) r hr (by omega) (cap true)
  have cf (i) (hi : i ∈ t) : (c i).1=false := (mem_filter.mp (st hi)).2
  have ct (i) (hi : i ∈ u) : (c i).1=true := (mem_filter.mp (su hi)).2
  let v : I → Fin d → ℝ := fun i =>
    if i ∈ t then spike (0+f i) else if i ∈ u then spike (n+g i) else endVec (n+m) (c i)
  refine ⟨v,?_⟩
  intro x eq j
  by_cases hn : j.val<n
  · apply killPair pf cf (w:=0) _ j (by omega) (by omega)
    intro i hi
    simpa only [v,if_pos hi] using eq i
  by_cases hm : j.val<n+m
  · apply killPair pg ct (w:=n) _ j (by omega) hm
    intro i hi
    have e : i ∉ t := by intro l;have := ct i hi;simp [cf i l] at this
    simpa only [v,if_neg e,if_pos hi] using eq i
  have rr : r=3 := by omega
  apply endZero (w:=n+m) (by omega) x _ j (by omega)
  intro b a
  have aux : ∃ i, i ∉ t ∧ i ∉ u ∧ c i=(b,a) := by
    cases b
    · obtain ⟨i,hi,ne,e⟩ := tf rr a
      have l := (mem_filter.mp hi).2
      exact ⟨i,ne,by intro y;have := ct i y;simp [l] at this,Prod.ext l e⟩
    obtain ⟨i,hi,ne,e⟩ := ug rr a
    have l := (mem_filter.mp hi).2
    exact ⟨i,by intro y;have := cf i y;simp [l] at this,ne,Prod.ext l e⟩
  obtain ⟨i,ni,mi,e⟩ := aux
  simpa only [v,if_neg ni,if_neg mi,e] using eq i
end Tri119
#print axioms Tri119.prepPairs
#print axioms Tri119.endZero
#print axioms Tri119.balanced

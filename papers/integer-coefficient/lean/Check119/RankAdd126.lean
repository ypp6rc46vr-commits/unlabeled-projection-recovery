import Check119.Ranks63
namespace RankAdd126
open Finset Ranks63
set_option maxHeartbeats 900000

theorem sharp (p : ℕ) (hp : 4 ≤ p) :
    (2:ℝ)^p ≤ ((p:ℝ)-1) * p.choose (p/2) := by
  let z := p.choose (p/2)
  have h : p+1 ≤ z := by
    apply le_trans _ (Nat.choose_le_middle 2 p)
    rw [Nat.choose_two_right]
    have a := Nat.mul_le_mul_left (p-1) hp
    have b : (p-1)*p=p*(p-1) := mul_comm _ _
    omega
  have hi : ∑ i ∈ Ico 2 (p-1), p.choose i ≤ (p-3)*z := by
    calc
      _ ≤ ∑ _i ∈ Ico 2 (p-1), z := sum_le_sum fun i _ => Nat.choose_le_middle i p
      _ = _ := by simp [Nat.sub_sub]
  have hl := sum_range_add_sum_Ico (fun i => p.choose i) (show 2 ≤ p-1 by omega)
  have he : p.choose (p-1) = p := by rw [Nat.choose_symm (by omega : 1 ≤ p),Nat.choose_one_right]
  have a : ∑ i ∈ range 2,p.choose i = 1+p := by simp [sum_range_succ]
  have b : ∑ i ∈ range p,p.choose i = (∑ i ∈ range (p-1),p.choose i)+p := by
    conv => lhs; arg 1; arg 1; rw [show p=p-1+1 by omega]
    rw [sum_range_succ,he]
  have f := Nat.sum_range_choose p
  rw [sum_range_succ,b,Nat.choose_self] at f
  rw [a] at hl
  dsimp at hl
  have g : (p-1)*z=(p-3)*z+2*z := by
    rw [← Nat.add_mul]; congr 1; omega
  have l : 2^p ≤ (p-1)*p.choose (p/2) := by change 2^p ≤ (p-1)*z; omega
  have t : (2:ℝ)^p ≤ (↑(p-1:ℕ):ℝ)*p.choose (p/2) := by exact_mod_cast l
  rwa [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at t

theorem numeric (p : ℕ) (hp : 3 ≤ p) (h : ℕ → ℝ) (r N : ℝ)
    (z : h 0=1) (b : h 1=r+1) (rec : ranks p h)
    (pair : h (p/2)+h (p-p/2) ≤ N) :
    let u := 1+(r-p)*(p-2)/(p*(p-1:ℝ))
    let v := 2*(r-p)/(p*(p-1:ℝ))
    u*(2^p+(p.choose (p/2):ℝ))+2*v ≤ N := by
  intro u v
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have pos : (0:ℝ) < p := by linarith
  have pos' : (0:ℝ)<p-1 := by linarith
  have bal : (p:ℝ)*v+2*(1-u-v)=0 := by unfold u v; field_simp; ring
  have init : u*(p+1:ℝ)+v ≤ h 1 := by
    rw [b];apply le_of_eq;unfold u v;field_simp;ring
  have part (a : ℕ) (x : 1 ≤ a) (y : a ≤ p) : u*B p a + v ≤ h a := by
    cases a with
    | zero => omega
    | succ t => exact (grow p t (by omega) h z rec u v bal init).1
  have k := (add_le_add (part (p/2) (by omega) (by omega)) (part (p-p/2) (by omega) (by omega))).trans pair
  rw [add_add_add_comm,←mul_add,central _ _ _ (by omega)] at k
  linarith

theorem cutoff (p : ℕ) (hp : 3 ≤ p) (h : ℕ → ℝ) (r N : ℝ)
    (z : h 0=1) (b : h 1=r+1) (rec : ranks p h)
    (pair : h (p/2)+h (p-p/2) ≤ N) (small : N < 2^(p+2)) :
    r < 4*p := by
  have a := numeric p hp h r N z b rec pair
  by_contra! bad
  by_cases e : p=3
  · subst p; norm_num [Nat.choose] at a bad small; linarith
  have d : 4 ≤ p := by omega
  have d' : (4:ℝ) ≤ p := by exact_mod_cast d
  have pos : (0:ℝ) < p := by linarith
  have pos' : (0:ℝ)<p-1 := by linarith
  have l : (4*(p:ℝ)-7)/(p-1) ≤ 1+(r-p)*(p-2)/(p*(p-1:ℝ)) := by
    field_simp
    nlinarith
  have g := mul_le_mul_of_nonneg_right l (show 0 ≤ 2^p+(p.choose (p/2):ℝ) by positivity)
  have w : 0 ≤ 2*(r-p)/(p*(p-1:ℝ)) := div_nonneg (by linarith) (by positivity)
  have t : (2:ℝ)^(p+2) ≤ (4*(p:ℝ)-7)/(p-1)*(2^p+(p.choose (p/2):ℝ)) := by
    rw [pow_add]
    field_simp
    nlinarith [sharp p d,mul_nonneg (show 0 ≤ (p:ℝ)-4 by linarith)
      (show 0 ≤ (p.choose (p/2):ℝ) by positivity)]
  linarith
end RankAdd126

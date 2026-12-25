module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic

/-! Uniform remainders for retaining degrees at most four in powers
of four graded terms in a normed ring. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormOneClass A]

theorem norm_crossoverNoncommPow_sub_pow_le {x y : A} {r : ℝ}
    (hx : ‖x‖≤r) (hy : ‖y‖≤r) (m : ℕ) :
    ‖x^(m+1)-y^(m+1)‖≤((m+1:ℕ):ℝ)*r^m*‖x-y‖ := by
  have hr : 0≤r := (norm_nonneg x).trans hx
  induction m with
  | zero => simp
  | succ m ih =>
    have he : x^(m+1+1)-y^(m+1+1)=x^(m+1)*(x-y)+(x^(m+1)-y^(m+1))*y := by
      rw [pow_succ x,pow_succ y]
      noncomm_ring
    rw [he]
    have hX : ‖x^(m+1)‖≤r^(m+1) := (norm_pow_le _ _).trans (by gcongr)
    calc
      _ ≤ ‖x^(m+1)‖*‖x-y‖+‖x^(m+1)-y^(m+1)‖*‖y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r^(m+1)*‖x-y‖+(((m+1:ℕ):ℝ)*r^m*‖x-y‖)*r :=
        add_le_add (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
          (mul_le_mul ih hy (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; rw [pow_succ r]; ring

def crossoverGradedSquare (a b c : A) : A := a^2+(a*b+b*a)+b^2+(a*c+c*a)

def crossoverGradedCube (a b : A) : A := a^3+(a^2*b+(a*b)*a+b*a^2)

set_option maxHeartbeats 4800000 in
theorem norm_crossoverGradedFourthPowers_sub_le {a b c d : A} {r : ℝ}
    (hr : 0≤r) (hr₁ : r≤1)
    (ha : ‖a‖≤r) (hb : ‖b‖≤r^2) (hc : ‖c‖≤r^3) (hd : ‖d‖≤r^4) :
    let s := a+b+c+d
    ‖s^2-crossoverGradedSquare a b c‖≤10*r^5 ∧
      ‖s^3-crossoverGradedCube a b‖≤60*r^5 ∧ ‖s^4-a^4‖≤768*r^5 := by
  intro s
  let u := c+d
  let t := b+u
  have hs : s=a+t := by dsimp only [s,t,u]; abel
  have h65 : r^6≤r^5 := pow_le_pow_of_le_one hr hr₁ (by decide)
  have h43 : r^4≤r^3 := pow_le_pow_of_le_one hr hr₁ (by decide)
  have h32 : r^3≤r^2 := pow_le_pow_of_le_one hr hr₁ (by decide)
  have h21 : r^2≤r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr hr₁ (by decide : 1≤2)
  have hu : ‖u‖≤2*r^3 := (norm_add_le _ _).trans ((add_le_add hc (hd.trans h43)).trans_eq (by ring))
  have ht : ‖t‖≤3*r^2 :=
    (norm_add_le _ _).trans ((add_le_add hb (hu.trans
      (mul_le_mul_of_nonneg_left h32 (by norm_num)))).trans_eq (by ring))
  have hNormS : ‖s‖≤4*r := by
    rw [hs]
    calc
      _ ≤ r+3*r^2 := (norm_add_le _ _).trans (add_le_add ha ht)
      _ ≤ r+3*r := add_le_add le_rfl (mul_le_mul_of_nonneg_left h21 (by norm_num))
      _ = _ := by ring
  have hFil {X Y : A} {x y : ℝ} (hX : ‖X‖≤x) (hY : ‖Y‖≤y) : ‖X*Y‖≤x*y :=
    (norm_mul_le _ _).trans (mul_le_mul hX hY (norm_nonneg _) ((norm_nonneg _).trans hX))
  have hQ2 : ‖s^2-crossoverGradedSquare a b c‖≤10*r^5 := by
    have he : s^2-crossoverGradedSquare a b c=(a*d+d*a)+(b*u+u*b)+u^2 := by
      dsimp only [s,u,crossoverGradedSquare]
      noncomm_ring
    rw [he]
    have h₁ : ‖a*d+d*a‖≤2*r^5 :=
      (norm_add_le _ _).trans ((add_le_add (hFil ha hd) (hFil hd ha)).trans_eq (by ring))
    have h₂ : ‖b*u+u*b‖≤4*r^5 :=
      (norm_add_le _ _).trans ((add_le_add (hFil hb hu) (hFil hu hb)).trans_eq (by ring))
    have h₃ : ‖u^2‖≤4*r^5 := by
      rw [pow_two u]
      refine (hFil hu hu).trans ?_
      rw [show (2*r^3)*(2*r^3)=4*r^6 by ring]
      exact mul_le_mul_of_nonneg_left h65 (by norm_num)
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))
  have hQ3 : ‖s^3-crossoverGradedCube a b‖≤60*r^5 := by
    have he : s^3-crossoverGradedCube a b=
        (a^2*u+(a*u)*a+u*a^2)+(a*t^2+(t*a)*t+t^2*a)+t^3 := by
      rw [hs]
      dsimp only [t,crossoverGradedCube]
      noncomm_ring
    rw [he]
    have hA₂ : ‖a^2‖≤r^2 := by rw [pow_two a,pow_two r]; exact hFil ha ha
    have hT₂ : ‖t^2‖≤(3*r^2)^2 := by rw [pow_two t,pow_two (3*r^2)]; exact hFil ht ht
    have h₁ : ‖a^2*u+(a*u)*a+u*a^2‖≤6*r^5 := by
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add (hFil hA₂ hu) (hFil (hFil ha hu) ha))) (hFil hu hA₂)).trans_eq (by ring))
    have h₂ : ‖a*t^2+(t*a)*t+t^2*a‖≤27*r^5 := by
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add (hFil ha hT₂) (hFil (hFil ht ha) ht))) (hFil hT₂ ha)).trans_eq (by ring))
    have h₃ : ‖t^3‖≤27*r^5 := by
      have h : ‖t^3‖≤(3*r^2)^3 := (norm_pow_le _ _).trans (by gcongr)
      refine h.trans ?_
      rw [show (3*r^2)^3=27*r^6 by ring]
      exact mul_le_mul_of_nonneg_left h65 (by norm_num)
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))
  have hQ4 : ‖s^4-a^4‖≤768*r^5 := by
    have ha' : ‖a‖≤4*r := ha.trans (by linarith only [hr])
    have h := norm_crossoverNoncommPow_sub_pow_le hNormS ha' 3
    have hd' : s-a=t := by rw [hs]; abel
    rw [hd'] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by norm_num; ring))
  exact ⟨hQ2,hQ3,hQ4⟩

end NHBandPoisson

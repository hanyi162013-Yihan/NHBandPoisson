module

public import NHBandPoisson.CriticalRingConditionalMaximumGaussianTail
public import NHBandPoisson.RingEigenlineLogSquaredClipping

/-! A width-uniform Gaussian bound in the logarithmic threshold. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 7000000 in
theorem exists_eventually_rightPointwiseEigenlineKernel_critical_maximum_widthUniformGaussianTail
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hRef : ∀ x ≥ x₀, ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-(1/2:ℝ) → 0 < W →
      ∀ {ℓ : ℕ}, 0 < ℓ → (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)).real
        {f | x < ‖f‖} ≤ 12*Real.exp (-(1/576:ℝ)*x^2)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ≥ x₀,
      (rightPointwiseEigenlineKernel (m n+1) (k n) (z n)).real
        (criticalBlockMaximumAtMost (k n) (Real.exp (2*Real.sqrt A*x)))ᶜ ≤
          C * Real.exp (-(1/1152:ℝ)*x^2) := by
  let a := 2*Real.sqrt A
  let R := (1+|Real.log (2*A)|)/a
  let b : ℝ := 1/1152
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hb : 0 < b := by dsimp [b]; norm_num
  obtain ⟨K,hK,hCmp⟩ := exists_eventually_rightEigenlineIncrementLaw_le_quad_of_logSquaredClipping
    m k z hk hz hWidth hBulk hA.le hB (D := 2+2*b*R^2) (by positivity) hRatio hEnergy
  let C := 2*A+K*(Real.sqrt (2*A)+Real.sqrt 12)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hCmp,hBulk,hRatio,hWidth.eventually_ge_atTop (Real.exp 1)] with n hCn hBn hRn hWn x hx
  let W : ℝ := (m n+2:ℕ)
  let ℓ := k n+1
  let q := ‖z n‖^2
  let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements ℓ))
  let Q := (quadraticRingGaussianIncrementLaw q W (k n) : Measure (RingIncrements ℓ))
  let S := ringScaledBlockMassReadout ℓ W
  let t := Real.exp (2*Real.sqrt A*x)
  let E : Set (RingIncrements ℓ) := {y | t < ‖S y‖}
  have hW : 0 < W := by dsimp [W]; positivity
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).norm.measurable
  have hQ : Q.real E ≤ 12*Real.exp (-(1/576:ℝ)*x^2) :=
    (measureReal_quadraticRing_scaledMass_gt_le_pathNorm (k := k n) (q := q) hRn x).trans (hRef x hx (sq_nonneg _) hBn hW (Nat.succ_pos _))
  rw [rightPointwiseEigenlineKernel_real_criticalBlockMaximum_eq (m n) (k n) (hk n)]
  let w := Real.log W
  let g := Real.exp (-b*x^2)
  have hw : 1 ≤ w := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos _) hWn
  have hg : 0 < g := Real.exp_pos _
  have hxPos : 0 ≤ x := hx₀.trans hx
  have hg₁ : g ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg x))
  change P.real E ≤ C*g
  by_cases hX : x ≤ R*w
  · let u := 2*w+2*b*x^2
    have hu : 0 < u := by dsimp [u]; positivity [zero_lt_one.trans_le hw]
    have hU : u ≤ (2+2*b*R^2)*w^2 := by
      have h1 : w ≤ w^2 := by
        rw [pow_two]
        exact le_mul_of_one_le_left (by positivity : 0 ≤ w) hw
      have h2 := pow_le_pow_left₀ hxPos hX 2
      rw [mul_pow] at h2
      calc
        _ ≤ 2*w^2+2*b*(R^2*w^2) := add_le_add
          (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = _ := by ring
    let e := 2*(ℓ:ℝ)*Real.exp (-u)
    have he : e ≤ 2*A*g^2 := by
      have hW₁ : 1 ≤ W := by dsimp [W]; exact_mod_cast (show 1 ≤ m n+2 by omega)
      have heq : Real.exp (-u) = (W^2)⁻¹*g^2 := by
        rw [show -u = -(2*w)+2*(-b*x^2) by dsimp [u]; ring,
          Real.exp_add,Real.exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) from rfl,
          Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hW]
      calc
        e = 2*((ℓ:ℝ)/W)*W⁻¹*g^2 := by dsimp [e]; rw [heq]; ring
        _ ≤ 2*A*1*g^2 := by
          have hInv : W⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW₁
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hRn (by norm_num)) hInv
              (inv_nonneg.mpr hW.le) (by positivity)) (sq_nonneg g)
        _ = _ := by ring
    have hE₀ : e ≤ 2*A*g := he.trans
      (mul_le_mul_of_nonneg_left (by
        rw [pow_two]
        exact mul_le_of_le_one_right hg.le hg₁) (by positivity))
    have hESq : Real.sqrt e ≤ Real.sqrt (2*A)*g := by
      refine (Real.sqrt_le_sqrt he).trans_eq ?_
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2*A),Real.sqrt_sq hg.le]
    have hQSq : Real.sqrt (Q.real E) ≤ Real.sqrt 12*g :=
      (Real.sqrt_le_sqrt hQ).trans_eq (sqrt_quadraticRingPathGaussianTail x)
    calc
      _ ≤ e+K*(Real.sqrt e+Real.sqrt (Q.real E)) := hCn u hu hU E hE
      _ ≤ 2*A*g+K*(Real.sqrt (2*A)*g+Real.sqrt 12*g) :=
        add_le_add hE₀ (mul_le_mul_of_nonneg_left (add_le_add hESq hQSq) hK.le)
      _ = _ := by dsimp [C]; ring
  · have hSize : 2*(ℓ:ℝ) ≤ t := by
      have hLW : (ℓ:ℝ) ≤ A*W := (div_le_iff₀ hW).mp hRn
      refine (mul_le_mul_of_nonneg_left hLW (by norm_num)).trans ?_
      rw [← mul_assoc,← Real.exp_log (mul_pos (by norm_num : (0:ℝ) < 2) hA),
        ← Real.exp_log hW,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge hX) ha.le
      have he : a*(R*w) = (1+|Real.log (2*A)|)*w := by dsimp [R]; field_simp [ha.ne']
      rw [he] at h
      have hLog : Real.log (2*A) ≤ |Real.log (2*A)| * w :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hw)
      exact (by nlinarith only [hLog,h] : Real.log (2*A)+w ≤ a*x)
    have hEmpty : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hS : ‖S y‖ ≤ 2*(ℓ:ℝ) := norm_ringScaledBlockMassReadout_le_length (k n) hW y
      exact (not_le_of_gt (show t < ‖S y‖ from hy)) (hS.trans hSize)
    rw [hEmpty]
    simpa only [measureReal_empty] using (mul_nonneg (by dsimp [C]; positivity) hg.le)

end NHBandPoisson

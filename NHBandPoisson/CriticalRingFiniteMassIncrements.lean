module

public import NHBandPoisson.QuadraticRingMassIncrementMoments
public import NHBandPoisson.CriticalRingFiniteMassMomentBounds

/-! The actual finite mass profiles inherit the square-root
increment scale at each pair of distinct ring sites. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem inv_length_le_dist_quadraticRingSiteTime {ℓ : ℕ} {i j : Fin ℓ} (hij : i ≠ j) :
    (ℓ:ℝ)⁻¹ ≤ dist (quadraticRingSiteTime i) (quadraticRingSiteTime j) := by
  have hℓ : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr i.pos
  change (ℓ:ℝ)⁻¹ ≤ |(i.val:ℝ)/(ℓ:ℝ)-(j.val:ℝ)/(ℓ:ℝ)|
  rw [← sub_div,abs_div,abs_of_pos hℓ,← one_div]
  apply div_le_div_of_nonneg_right _ hℓ.le
  rcases lt_or_gt_of_ne (fun h : i.val = j.val ↦ hij (Fin.ext h)) with hi | hj
  · have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hi
    rw [abs_of_nonpos (by linarith : (i.val:ℝ)-(j.val:ℝ) ≤ 0)]
    linarith
  · have h : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hj
    rw [abs_of_nonneg (by linarith : 0 ≤ (i.val:ℝ)-(j.val:ℝ))]
    linarith

def normalizedRingGridMassIncrementPow {ℓ : ℕ} (i j : Fin ℓ) (p : ℕ)
    (f : C(unitInterval, ℝ)) : ℝ :=
  |f (quadraticRingSiteTime i)-f (quadraticRingSiteTime j)|^p /
    (Real.sqrt (dist (quadraticRingSiteTime i) (quadraticRingSiteTime j)))^p

theorem continuous_normalizedRingGridMassIncrementPow {ℓ : ℕ} (i j : Fin ℓ) (p : ℕ) :
    Continuous (normalizedRingGridMassIncrementPow i j p) :=
  (((continuous_eval_const _).sub (continuous_eval_const _)).abs.fun_pow _).div_const _

theorem normalizedRingGridMassIncrementPow_nonneg {ℓ : ℕ} (i j : Fin ℓ) (p : ℕ)
    (f : C(unitInterval, ℝ)) : 0 ≤ normalizedRingGridMassIncrementPow i j p f :=
  div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (Real.sqrt_nonneg _) _)

theorem normalizedRingGridMassIncrementPow_scaledReadout_le (k : ℕ) {W : ℝ}
    (hW : 0 < W) (i j : Fin (k+1)) (p : ℕ) (y : RingIncrements (k+1)) :
    normalizedRingGridMassIncrementPow i j p (ringScaledBlockMassReadout (k+1) W y) ≤
      (4*(((k+1:ℕ):ℝ))^2)^p := by
  by_cases hp : p=0
  · simp [hp, normalizedRingGridMassIncrementPow]
  by_cases hij : i=j
  · subst j
    simpa [hp,normalizedRingGridMassIncrementPow] using
      (by positivity : (0:ℝ) ≤ (4*(((k+1:ℕ):ℝ))^2)^p)
  let L : ℝ := (k+1:ℕ)
  let f := ringScaledBlockMassReadout (k+1) W y
  let s := quadraticRingSiteTime i
  let t := quadraticRingSiteTime j
  let d := dist s t
  have hL : 0 < L := by dsimp [L]; positivity
  have hL₁ : 1 ≤ L := by dsimp [L]; exact_mod_cast Nat.succ_pos k
  have hd : L⁻¹ ≤ d := inv_length_le_dist_quadraticRingSiteTime hij
  have hd' : 0 < d := (inv_pos.mpr hL).trans_le hd
  have hs : L⁻¹ ≤ Real.sqrt d := by
    calc
      _ ≤ Real.sqrt (L⁻¹) := by
        have hB : Real.sqrt (L⁻¹) ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hL₁)
        calc
          _ = Real.sqrt (L⁻¹)*Real.sqrt (L⁻¹) :=
            (Real.mul_self_sqrt (inv_nonneg.mpr hL.le)).symm
          _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) hB
      _ ≤ _ := Real.sqrt_le_sqrt hd
  have hNorm : |f s-f t| ≤ 4*L := by
    have he := (norm_sub_le (f s) (f t)).trans
      (add_le_add (f.norm_coe_le_norm s) (f.norm_coe_le_norm t))
    rw [Real.norm_eq_abs] at he
    refine he.trans ?_
    have h := norm_ringScaledBlockMassReadout_le_length k hW y
    change ‖f‖ ≤ 2*L at h
    linarith
  change |f s-f t|^p/(Real.sqrt d)^p ≤ (4*L^2)^p
  rw [← div_pow]
  apply pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  refine (div_le_div_of_nonneg_right hNorm (Real.sqrt_nonneg _)).trans ?_
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hd')).mpr
  have he : 4*L = (4*L^2)*L⁻¹ := by field_simp [hL.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

set_option maxHeartbeats 6000000 in
theorem exists_eventually_integral_normalizedRingGridMassIncrementPow_rightEigenline_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ i j : Fin (k n+1),
      let S := ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ)
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
      (∫ y, normalizedRingGridMassIncrementPow i j p (S y) ∂P) ≤ C := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) : ℝ := (k n+1:ℕ)
  let q (n : ℕ) := ‖z n‖^2
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hLL : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK)
  have hQL : Tendsto q atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hLL).const_mul B
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall hq) ?_ h
    filter_upwards [hEnergy] with n hn
    exact (le_div_iff₀ (hL n)).mpr (by simpa only [mul_comm] using hn)
      |>.trans_eq (div_eq_mul_inv B (L n))
  have hBulk : ∀ᶠ n in atTop, q n ≤ 1-(1/2:ℝ) :=
    (hQL.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1-1/2))).mono fun _ hn ↦ hn.le
  obtain ⟨K,hK',d,hd,hCmp⟩ := exists_eventually_integral_rightEigenline_le_for_polynomial_tests
    m k z hk hz hWidth hBulk hA.le hB hRatio hEnergy (3*p)
  obtain ⟨M,hM,hRef⟩ := exists_integral_abs_massIncrement_pow_quadraticRing_le
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hA (p*2) (by positivity)
  refine ⟨1+K*Real.sqrt M,by positivity,?_⟩
  filter_upwards [hCmp,hBulk,hRatio,hWidth.eventually_ge_atTop (4*A^2),
    hd.eventually (Iio_mem_nhds zero_lt_one)] with n hCn hBn hRn hWn hdn i j S P
  let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n+1)))
  let F (y : RingIncrements (k n+1)) := normalizedRingGridMassIncrementPow i j p (S y)
  let s := quadraticRingSiteTime i
  let t := quadraticRingSiteTime j
  have hF : Measurable F := (continuous_normalizedRingGridMassIncrementPow i j p).measurable.comp
    (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
  have hSize : 4*(L n)^2 ≤ (W n)^3 := by
    have h := (div_le_iff₀ (hW n)).mp hRn
    have hs := pow_le_pow_left₀ (hL n).le h 2
    rw [mul_pow] at hs
    calc
      _ ≤ (4*A^2)*(W n)^2 := by linarith only [hs]
      _ ≤ W n*(W n)^2 := mul_le_mul_of_nonneg_right hWn (sq_nonneg _)
      _ = _ := by ring
  have hDom (y : RingIncrements (k n+1)) : |F y| ≤ (W n)^(3*p) := by
    rw [abs_of_nonneg (normalizedRingGridMassIncrementPow_nonneg _ _ _ _),pow_mul]
    exact (normalizedRingGridMassIncrementPow_scaledReadout_le (k n) (hW n) i j p y).trans
      (pow_le_pow_left₀ (by positivity) hSize _)
  have hSq : (∫ y, (F y)^2 ∂Q) ≤ M := by
    by_cases hij : i=j
    · subst j
      simpa only [F,normalizedRingGridMassIncrementPow,sub_self,abs_zero,zero_pow hp.ne',
        zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero] using hM.le
    have hDist : 0 < dist s t := (inv_pos.mpr (hL n)).trans_le (inv_length_le_dist_quadraticRingSiteTime hij)
    have h := hRef (hq n) hBn (hW n) (k n) hRn s t
    change (∫ y, |S y s-S y t|^(p*2) ∂Q) ≤ M*(Real.sqrt (dist s t))^(p*2) at h
    change (∫ y, (|S y s-S y t|^p/(Real.sqrt (dist s t))^p)^2 ∂Q) ≤ M
    simp only [div_pow,← pow_mul,integral_div]
    exact (div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hDist) _)).mpr h
  exact (le_abs_self _).trans ((hCn F hF hDom).trans
    (add_le_add hdn.le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSq) hK'.le)))

end NHBandPoisson

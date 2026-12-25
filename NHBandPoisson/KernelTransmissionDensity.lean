module

public import NHBandPoisson.OpenKernelD2Gibbs
public import NHBandPoisson.OpenKernelD2Slopes
public import NHBandPoisson.PathGibbsFiniteness
public import NHBandPoisson.DensityShiftMoment
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! The tilted Gibbs weight for the kernel-line transmission estimate. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {k n : ℕ}

noncomputable def kernelTransmissionCoefficient (k n : ℕ) (z : ℂ) (θ : ℝ) : Fin (n+1) → ℝ :=
  openKernelEnergyCoefficient (‖z‖^2) θ (pathKernelAnchor k n)

theorem kernelTransmissionCoefficient_mem (z : ℂ) (hz : ‖z‖^2≤1) (θ : ℝ)
    (hθ : 0≤θ) (hθ' : θ≤1) (b : Fin (n+1)) :
    0≤kernelTransmissionCoefficient k n z θ b ∧ kernelTransmissionCoefficient k n z θ b≤1 := by
  unfold kernelTransmissionCoefficient openKernelEnergyCoefficient
  split
  · exact ⟨mul_nonneg (sub_nonneg.mpr hθ') (sq_nonneg _),
      (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hθ])).trans hz⟩
  · exact ⟨sq_nonneg _,hz⟩

theorem kernelTransmissionCoefficient_interior (k : ℕ) (z : ℂ) (θ : ℝ)
    (b : Fin (n+1)) (hb : b≠Fin.last n) :
    kernelTransmissionCoefficient k n z θ b=‖z‖^2 := by
  unfold kernelTransmissionCoefficient openKernelEnergyCoefficient
  exact ite_eq_right hb

noncomputable def kernelTransmissionLogPrefactor (k : ℕ) (hk : 0 < k) (z : ℂ) (θ p : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Real.log (kernelReferencePrefactor k hk z x θ)-p*∑ e, x e

noncomputable def kernelTransmissionWeight (k : ℕ) (hk : 0 < k) (z : ℂ) (θ p : ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  openPathGibbsWeight (kernelTransmissionCoefficient k n z θ) (k+1 : ℕ)
    (kernelTransmissionLogPrefactor k hk z θ p) x

theorem abs_kernelTransmissionLogPrefactor_sub_le (hk : 0 < k) (z : ℂ) (θ p : ℝ)
    (hθ : 0≤θ) (hθ' : θ≤1) (x y : Fin n → ℝ) :
    |kernelTransmissionLogPrefactor k hk z θ p x-kernelTransmissionLogPrefactor k hk z θ p y| ≤
      (16+|p|)*∑ e, |x e-y e| := by
  unfold kernelTransmissionLogPrefactor
  rw [show Real.log (kernelReferencePrefactor k hk z x θ)-p*(∑ e, x e)-
      (Real.log (kernelReferencePrefactor k hk z y θ)-p*(∑ e, y e)) =
      (Real.log (kernelReferencePrefactor k hk z x θ)-Real.log (kernelReferencePrefactor k hk z y θ))-
      p*((∑ e, x e)-(∑ e, y e)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,← Finset.sum_sub_distrib,add_mul]
  exact add_le_add (log_kernelReferencePrefactor_sub_le hk z x y θ hθ hθ')
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (abs_nonneg p))

theorem continuous_kernelTransmissionLogPrefactor (hk : 0 < k) (z : ℂ) (θ p : ℝ)
    (hθ : 0≤θ) (hθ' : θ≤1) :
    Continuous (kernelTransmissionLogPrefactor (n := n) k hk z θ p) := by
  let C : ℝ≥0 := ⟨(16+|p|)*(n : ℝ),by positivity⟩
  apply (show LipschitzWith C (kernelTransmissionLogPrefactor (n := n) k hk z θ p) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have h : (∑ e : Fin n, |x e-y e|) ≤ (n : ℝ)*dist x y := by
    calc
      _ ≤ ∑ _e : Fin n, dist x y := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Real.dist_eq]
        exact dist_le_pi_dist x y j
      _ = _ := by simp
  change _ ≤ ((16+|p|)*(n : ℝ))*dist x y
  exact (abs_kernelTransmissionLogPrefactor_sub_le hk z θ p hθ hθ' x y).trans
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

theorem measurable_kernelTransmissionWeight (hk : 0 < k) (z : ℂ) (θ p : ℝ)
    (hθ : 0≤θ) (hθ' : θ≤1) :
    Measurable (kernelTransmissionWeight (n := n) k hk z θ p) :=
  measurable_openPathGibbsWeight _ _ (continuous_kernelTransmissionLogPrefactor hk z θ p hθ hθ').measurable

theorem sum_abs_openPathCoordinateShift (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (∑ j, |x j-openPathCoordinateShift x i t j|)=|t| := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [openPathCoordinateShift_off x t hj]
  · simp

theorem kernelTransmissionLogPrefactor_coordinate_le (hk : 0 < k) (z : ℂ) (θ p : ℝ)
    (hθ : 0≤θ) (hθ' : θ≤1) (hp : |p|≤1) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    kernelTransmissionLogPrefactor k hk z θ p x -
      kernelTransmissionLogPrefactor k hk z θ p (openPathCoordinateShift x i t) ≤ 17*|t| := by
  refine (le_abs_self _).trans ((abs_kernelTransmissionLogPrefactor_sub_le hk z θ p hθ hθ' _ _).trans ?_)
  rw [sum_abs_openPathCoordinateShift]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (abs_nonneg _)

theorem kernelTransmissionWeight_lintegral_ne_top (hk : 0 < k) (hkL : 34≤k)
    (z : ℂ) (hz : ‖z‖^2≤1) (θ p : ℝ) (hθ : 0≤θ) (hθ' : θ≤1) (hp : |p|≤1) :
    (∫⁻ x : Fin n → ℝ, kernelTransmissionWeight k hk z θ p x) ≠ ∞ := by
  have hL : (17 : ℝ)<((k+1 : ℕ) : ℝ)/2 := by
    have hk' : (34 : ℝ)≤k := by exact_mod_cast hkL
    push_cast
    linarith only [hk']
  refine openPathGibbsWeight_lintegral_ne_top _
    (fun b ↦ (kernelTransmissionCoefficient_mem z hz θ hθ hθ' b).1)
    (fun b ↦ (kernelTransmissionCoefficient_mem z hz θ hθ hθ' b).2) (by positivity) hL ?_
  intro x
  refine (le_abs_self _).trans ((abs_kernelTransmissionLogPrefactor_sub_le hk z θ p hθ hθ' x 0).trans ?_)
  simp only [Pi.zero_apply,sub_zero]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem kernelTransmissionWeight_tilt (hk : 0 < k) (z : ℂ) (θ p : ℝ) (x : Fin n → ℝ) :
    kernelTransmissionWeight k hk z θ p x = kernelTransmissionWeight k hk z θ 0 x * endpointRatioPower p x := by
  unfold kernelTransmissionWeight openPathGibbsWeight kernelTransmissionLogPrefactor endpointRatioPower
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  ring

end NHBandPoisson

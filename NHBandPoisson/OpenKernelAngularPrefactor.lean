module

public import NHBandPoisson.OpenKernelTerminalAngleFactor
public import NHBandPoisson.KernelThetaAffineMoment

/-! Integrate the two kernel cofactor branches with the terminal angular
weight. Clipping that rate gives a global log slope bound. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

def kernelReferenceAngularAverage {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin n → ℝ) (u : ℝ) : ℝ :=
  kernelThetaAffineMoment k (kernelReferenceBranchPrefactor (0 : Fin (k + 2)) 0 z y)
    (kernelReferenceBranchPrefactor 0 (kernelReferenceTransverseIndex (k + 1) (Nat.zero_lt_succ k)) z y) u

theorem kernelReferenceAngularAverage_eq_integral {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin n → ℝ) (u : ℝ) :
    kernelReferenceAngularAverage k z y u =
      ∫ θ, Real.exp (u * ((k + 2 : ℕ) : ℝ) * θ) *
        kernelReferencePrefactor (k + 1) (Nat.zero_lt_succ k) z y θ ∂kernelThetaLaw (k + 1) := by
  unfold kernelReferenceAngularAverage kernelThetaAffineMoment
  simp_rw [kernelReferencePrefactor_eq_branches]

private theorem kernelReferenceBranchPrefactor_pos {n k : ℕ} (a d : Fin (k + 2)) (z : ℂ) (y : Fin n → ℝ) :
    0 < kernelReferenceBranchPrefactor a d z y :=
  mul_pos (openPathPrefactorMass_pos y) (kernelReferenceBranchSum_pos (by omega) a d z y)

theorem kernelReferenceAngularAverage_pos {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 < kernelReferenceAngularAverage k z y u := by
  have ha := kernelReferenceBranchPrefactor_pos (0 : Fin (k + 2)) 0 z y
  have hb := kernelReferenceBranchPrefactor_pos 0 (kernelReferenceTransverseIndex (k + 1) (Nat.zero_lt_succ k)) z y
  exact (by positivity : 0 < _ / ((k + 2 : ℕ) : ℝ) + _ / 2).trans_le
    (kernelThetaAffineMoment_lower k ha.le hb.le hu)

theorem kernelReferenceAngularAverage_profile_le {n : ℕ} (k : ℕ) (z : ℂ) (x y : Fin n → ℝ) (u : ℝ) :
    kernelReferenceAngularAverage k z x u ≤
      Real.exp (16 * ∑ i, |x i - y i|) * kernelReferenceAngularAverage k z y u := by
  let W : ℝ := (k + 2 : ℕ)
  let P (y : Fin n → ℝ) := kernelReferencePrefactor (k + 1) (Nat.zero_lt_succ k) z y
  let F (y : Fin n → ℝ) (θ : ℝ) := Real.exp (u * W * θ) * P y θ
  let B := Real.exp (16 * ∑ i, |x i - y i|)
  have hF (y : Fin n → ℝ) : Integrable (F y) (kernelThetaLaw (k + 1)) :=
    integrable_kernelTheta_boundedContinuous _
      ((by unfold W; fun_prop : Continuous (fun θ : ℝ ↦ Real.exp (u * W * θ))).mul
        (continuous_kernelReferencePrefactor_angle (Nat.zero_lt_succ k) z y))
  rw [kernelReferenceAngularAverage_eq_integral, kernelReferenceAngularAverage_eq_integral]
  change (∫ θ, F x θ ∂kernelThetaLaw (k + 1)) ≤ B * ∫ θ, F y θ ∂kernelThetaLaw (k + 1)
  rw [← integral_const_mul]
  apply integral_mono_ae (hF x) ((hF y).const_mul B)
  filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
  unfold F
  exact (mul_le_mul_of_nonneg_left (kernelReferencePrefactor_le (Nat.zero_lt_succ k) z x y θ hθ.1 hθ.2)
    (Real.exp_pos _).le).trans_eq (by unfold B P; ring)

theorem abs_log_kernelReferenceAngularAverage_profile_sub_le {n : ℕ} (k : ℕ) (z : ℂ)
    (x y : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (kernelReferenceAngularAverage k z x u) - Real.log (kernelReferenceAngularAverage k z y u)| ≤
      16 * ∑ i, |x i - y i| := by
  have hx := kernelReferenceAngularAverage_pos k z x hu
  have hy := kernelReferenceAngularAverage_pos k z y hu
  have hxy := Real.log_le_log hx (kernelReferenceAngularAverage_profile_le k z x y u)
  have hyx := Real.log_le_log hy (kernelReferenceAngularAverage_profile_le k z y x u)
  rw [Real.log_mul (Real.exp_ne_zero _) hy.ne', Real.log_exp] at hxy
  rw [Real.log_mul (Real.exp_ne_zero _) hx.ne', Real.log_exp] at hyx
  simp_rw [abs_sub_comm (y _)] at hyx
  rw [abs_le]
  constructor <;> linarith only [hxy, hyx]

def openKernelClippedAngularRate (u : ℝ) : ℝ :=
  min (kernelTerminalAngularRate (2 / 5) u) (24 / 25)

theorem openKernelClippedAngularRate_eq_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    openKernelClippedAngularRate u = kernelTerminalAngularRate (2 / 5) u := by
  unfold openKernelClippedAngularRate
  apply min_eq_left
  have h := abs_kernelTerminalAngularRate_sub_le (q := 2 / 5) (by norm_num) u 0
  rw [kernelTerminalAngularRate_zero, sub_zero] at h
  have h' := (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 3 * (2 / 5) / 4)))
  linarith only [h']

def openKernelClippedLogPrefactor {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) : ℝ :=
  Real.log (kernelReferenceAngularAverage k z y (openKernelClippedAngularRate (y (Fin.last n))))

theorem abs_openKernelClippedLogPrefactor_sub_le {n k : ℕ} (hk : 100 ≤ k) (z : ℂ) (x y : Fin (n + 1) → ℝ) :
    |openKernelClippedLogPrefactor k z x - openKernelClippedLogPrefactor k z y| ≤
      (76516 : ℝ) * ∑ i, |x i - y i| := by
  let u := openKernelClippedAngularRate (x (Fin.last n))
  let v := openKernelClippedAngularRate (y (Fin.last n))
  let c : ℝ := 1 / 50
  let d : ℝ := 24 / 25
  let A (x : Fin (n + 1) → ℝ) (w : ℝ) := Real.log (kernelReferenceAngularAverage k z x w)
  have hu₀ : 0 ≤ u := le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num)
  have hv₀ : 0 ≤ v := le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num)
  have hu : u ≤ d := min_le_right _ _
  have hv : v ≤ d := min_le_right _ _
  have hGap : c * ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) - d * ((k + 2 : ℕ) : ℝ) := by
    have hk' : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold c d
    push_cast
    linarith only [hk']
  have hRate : |u - v| ≤ (3 / 10 : ℝ) * |x (Fin.last n) - y (Fin.last n)| := by
    have h := abs_min_sub_min_le_max (kernelTerminalAngularRate (2 / 5) (x (Fin.last n))) d
      (kernelTerminalAngularRate (2 / 5) (y (Fin.last n))) d
    simp only [sub_self, abs_zero] at h
    rw [max_eq_left (abs_nonneg (kernelTerminalAngularRate (2 / 5) (x (Fin.last n)) -
      kernelTerminalAngularRate (2 / 5) (y (Fin.last n))))] at h
    have h' := abs_kernelTerminalAngularRate_sub_le (q := 2 / 5) (by norm_num) (x (Fin.last n)) (y (Fin.last n))
    exact h.trans (by simpa only [show (3 * (2 / 5) / 4 : ℝ) = 3 / 10 by norm_num] using h')
  have hTerm : |x (Fin.last n) - y (Fin.last n)| ≤ ∑ i, |x i - y i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i - y i)) (Finset.mem_univ _)
  have hAngle : |A y u - A y v| ≤ (2 / c ^ 3 + 2 / c ^ 2) * |u - v| := by
    unfold A kernelReferenceAngularAverage
    exact abs_log_kernelThetaAffineMoment_sub_le k (kernelReferenceBranchPrefactor_pos _ _ _ _)
      (kernelReferenceBranchPrefactor_pos _ _ _ _) (by norm_num [c]) hu₀ hv₀ hu hv hGap
  change |A x u - A y v| ≤ _
  calc
    _ ≤ |A x u - A y u| + |A y u - A y v| := abs_sub_le _ _ _
    _ ≤ 16 * (∑ i, |x i - y i|) + (2 / c ^ 3 + 2 / c ^ 2) * ((3 / 10) * ∑ i, |x i - y i|) :=
      add_le_add (abs_log_kernelReferenceAngularAverage_profile_sub_le k z x y hu₀)
        (hAngle.trans (mul_le_mul_of_nonneg_left
          (hRate.trans (mul_le_mul_of_nonneg_left hTerm (by norm_num))) (by positivity [show 0 < c by norm_num [c]])))
    _ = _ := by norm_num [c]; ring

theorem continuous_openKernelClippedLogPrefactor {n k : ℕ} (hk : 100 ≤ k) (z : ℂ) :
    Continuous (openKernelClippedLogPrefactor (n := n) k z) := by
  let C : ℝ≥0 := ⟨76516 * ((n + 1 : ℕ) : ℝ), by positivity⟩
  apply (show LipschitzWith C (openKernelClippedLogPrefactor (n := n) k z) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have h : (∑ i : Fin (n + 1), |x i - y i|) ≤ ((n + 1 : ℕ) : ℝ) * dist x y := by
    calc
      _ ≤ ∑ _i : Fin (n + 1), dist x y :=
        Finset.sum_le_sum fun i _ ↦ by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
      _ = _ := by simp
  exact (abs_openKernelClippedLogPrefactor_sub_le hk z x y).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by
      change 76516 * (((n + 1 : ℕ) : ℝ) * dist x y) = (76516 * ((n + 1 : ℕ) : ℝ)) * dist x y
      ring))

end NHBandPoisson

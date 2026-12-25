module

public import NHBandPoisson.ShiftedSpectralMatrixTraceTilt
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The directional derivatives of the log spectral density give the
mean and variance of directional traces under the exact residual law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix ComplexConjugate ProbabilityTheory

namespace NHBandPoisson

variable {W L : ℕ}

theorem spectralTraceTilt_real_smul (W : ℕ) (t : ℝ) (u : ℂ) (A : BandMatrix W L) :
    spectralTraceTilt W (t • u) A = t * spectralTraceTilt W u A := by
  unfold spectralTraceTilt
  rw [smul_mul_assoc]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

set_option maxHeartbeats 1200000 in
theorem spectralTraceTilt_directional_moments_of_density
    (K : Kernel ℂ (BandMatrix W L)) (d : ℂ → ℝ≥0∞)
    (hd : ∀ z, 0 < (d z).toReal) (hDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (d z).toReal))
    (hTilt : ∀ z,
      let ν := shiftedSpectralMatrixLaw K
      Integrable (fun A ↦ Real.exp (spectralTraceTilt W z A)) (ν 0) ∧
      (∫ A, Real.exp (spectralTraceTilt W z A) ∂ν 0) =
        Real.exp (3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2) * (d z).toReal / (d 0).toReal ∧
      ν z = (ν 0).tilted (spectralTraceTilt W z))
    (u : ℂ) (t : ℝ) :
    let X := spectralTraceTilt (L := L) W u
    let ν := shiftedSpectralMatrixLaw K (t • u)
    let c := 3*(W:ℝ)*((W*L:ℕ):ℝ)*‖u‖^2
    let f (s : ℝ) := Real.log (d (s • u)).toReal
    MemLp X 2 ν ∧
      (∫ A, X A ∂ν) = 2*c*t + deriv f t ∧
      Var[X;ν] = 2*c + iteratedDeriv 2 f t := by
  dsimp only
  let X := spectralTraceTilt (L := L) W u
  let ν := shiftedSpectralMatrixLaw K
  let c := 3*(W:ℝ)*((W*L:ℕ):ℝ)*‖u‖^2
  let f (s : ℝ) := Real.log (d (s • u)).toReal
  let q (s : ℝ) := c*s^2
  let F (s : ℝ) := f s - Real.log (d 0).toReal
  have hExp : integrableExpSet X (ν 0) = univ := by
    apply eq_univ_of_forall
    intro s
    simpa only [X, integrableExpSet, mem_ofPred_eq, spectralTraceTilt_real_smul] using (hTilt (s • u)).1
  have ht : t ∈ interior (integrableExpSet X (ν 0)) := by simp [hExp]
  have hν : ν (t • u) = (ν 0).tilted (fun A ↦ t * X A) := by
    have hX : spectralTraceTilt (L := L) W (t • u) = (fun A ↦ t * X A) :=
      funext (spectralTraceTilt_real_smul W t u)
    simpa only [ν, hX] using (hTilt (t • u)).2.2
  have hcgf : cgf X (ν 0) = q + F := by
    funext s
    have h := (hTilt (s • u)).2.1
    simp only [spectralTraceTilt_real_smul] at h
    change Real.log (∫ A, Real.exp (s*X A) ∂ν 0) = q s + F s
    rw [h, Real.log_div (mul_ne_zero (Real.exp_ne_zero _) (hd _).ne') (hd 0).ne',
      Real.log_mul (Real.exp_ne_zero _) (hd _).ne', Real.log_exp]
    have hNorm : 3*(W:ℝ)*((W*L:ℕ):ℝ)*‖s • u‖^2 = q s := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      dsimp [q,c]
      ring
    rw [hNorm]
    dsimp [F,f]
    ring
  have hDiffRay : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s • u) := by fun_prop
  have hF : ContDiff ℝ (⊤ : ℕ∞) f := (hDiff.comp hDiffRay).log (fun s ↦ (hd (s • u)).ne')
  have hF' : ContDiff ℝ (⊤ : ℕ∞) F := hF.sub contDiff_const
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by dsimp [q]; fun_prop
  change MemLp X 2 (ν (t • u)) ∧ ((∫ A, X A ∂ν (t • u)) = 2*c*t + deriv f t) ∧
    Var[X;ν (t • u)] = 2*c + iteratedDeriv 2 f t
  rw [hν]
  refine ⟨memLp_tilted_mul ht 2, ?_, ?_⟩
  · rw [integral_tilted_mul_self ht, hcgf,
      deriv_add (hq.differentiable (by simp) t) (hF'.differentiable (by simp) t)]
    change deriv (fun s : ℝ ↦ c*s^2) t + deriv (fun s ↦ f s-Real.log (d 0).toReal) t = _
    rw [deriv_const_mul_field, deriv_pow_field, deriv_sub_const]
    norm_num
    ring
  · rw [variance_tilted_mul ht, hcgf]
    have hq₂ : ContDiffAt ℝ 2 q t := hq.contDiffAt.of_le (by simp)
    have hF₂ : ContDiffAt ℝ 2 F t := hF'.contDiffAt.of_le (by simp)
    have hf₂ : ContDiffAt ℝ 2 f t := hF.contDiffAt.of_le (by simp)
    have hFVar : iteratedDeriv 2 F t = iteratedDeriv 2 f t := by
      dsimp only [F]
      rw [iteratedDeriv_fun_sub hf₂
        (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ Real.log (d 0).toReal) t)]
      simp [iteratedDeriv_const]
    have hqVar : iteratedDeriv 2 q t = 2*c := by
      dsimp only [q]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      norm_num [Nat.descFactorial_self]
      ring
    rw [iteratedDeriv_add hq₂ hF₂, hqVar, hFVar]

theorem spectralTraceTilt_directional_moments_ring (hW : 0 < W) (hL : 4 ≤ L)
    (i : Site W L) (u : ℂ) (t : ℝ) :
    let X := spectralTraceTilt (L := L) W u
    let ν := shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i) (t • u)
    let c := 3*(W:ℝ)*((W*L:ℕ):ℝ)*‖u‖^2
    let f (s : ℝ) := Real.log (finiteRingDensity W L (s • u)).toReal
    MemLp X 2 ν ∧
      (∫ A, X A ∂ν) = 2*c*t + deriv f t ∧
      Var[X;ν] = 2*c + iteratedDeriv 2 f t := by
  have hL' : 0 < L := by omega
  have hd (z : ℂ) : 0 < (finiteRingDensity W L z).toReal := by
    apply ENNReal.toReal_pos _ (finiteRingDensity_ne_top hW hL' z)
    rw [← pinnedDiagonalSlicePartition_eq_ringDensity hW hL i]
    exact (ringPinnedDiagonalSlicePartition_pos hW hL i z).ne'
  exact spectralTraceTilt_directional_moments_of_density _ _ hd (contDiff_finiteRingDensity_toReal hW hL')
    (shifted_ringPointwiseSpectralMatrixKernel_eq_traceTilt hW hL i) u t

theorem spectralTraceTilt_directional_moments_open (hW : 0 < W) (hL : 0 < L)
    (i : Site W L) (u : ℂ) (t : ℝ) :
    let X := spectralTraceTilt (L := L) W u
    let ν := shiftedSpectralMatrixLaw (openPointwiseSpectralMatrixKernel i) (t • u)
    let c := 3*(W:ℝ)*((W*L:ℕ):ℝ)*‖u‖^2
    let f (s : ℝ) := Real.log (finiteOpenDensity W L (s • u)).toReal
    MemLp X 2 ν ∧
      (∫ A, X A ∂ν) = 2*c*t + deriv f t ∧
      Var[X;ν] = 2*c + iteratedDeriv 2 f t := by
  have hd (z : ℂ) : 0 < (finiteOpenDensity W L z).toReal :=
    ENNReal.toReal_pos (finiteOpenDensity_pos hW hL z).ne' (finiteOpenDensity_ne_top hW hL z)
  exact spectralTraceTilt_directional_moments_of_density _ _ hd (contDiff_finiteOpenDensity_toReal hW hL)
    (shifted_openPointwiseSpectralMatrixKernel_eq_traceTilt hW hL i) u t

end NHBandPoisson


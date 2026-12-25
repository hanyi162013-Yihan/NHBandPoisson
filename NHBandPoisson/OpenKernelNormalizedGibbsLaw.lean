module

public import NHBandPoisson.OpenKernelAngleGibbsLaw
public import NHBandPoisson.OpenPathAmplitudeBasis

/-! Normalize the tangent cofactors and account for the block-mass factors
produced by the change to path bonds. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

noncomputable def openKernelStandardize {W n : ℕ} (a : Fin W) : BandMatrix W (n+1) :=
  Matrix.diagonal (fun j ↦ if j=(Fin.last n,a) then 1 else (Real.sqrt (3 * W) : ℂ))

noncomputable def alignedPathNormalizedResidual (k : ℕ) {n : ℕ} (z : ℂ)
    (y : Fin n → ℝ) (A : BandMatrix (k+1) (n+1)) : BandMatrix (k+1) (n+1) :=
  openKernelFullResidual (alignedPathVector k y) (shiftedBandMatrix A z) *
    openPathAmplitudeBasis 0 (pinnedProfileMass (openPathCumulativeLog y)) * openKernelStandardize 0

noncomputable def alignedPathNormalizedCofactors (k : ℕ) {n : ℕ} (z : ℂ)
    (y : Fin n → ℝ) (A : BandMatrix (k+1) (n+1)) : Fin (k+1) → ℂ :=
  kernelAnchoredRowCofactor (alignedPathNormalizedResidual k z y A) (pathKernelAnchor k n)

noncomputable def pathKernelStandardizingFactor (k n : ℕ) : ℝ :=
  (3 * ((k+1 : ℕ) : ℝ)) ^ Fintype.card (DeletedSite (pathKernelAnchor k n))

noncomputable def pathKernelFreeMassProduct {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∏ e : Fin n, pinnedProfileMass (openPathCumulativeLog y) e.castSucc

theorem pathKernelStandardizingFactor_pos (k n : ℕ) :
    0 < pathKernelStandardizingFactor k n := by
  unfold pathKernelStandardizingFactor
  positivity

theorem pathKernelFreeMassProduct_pos {n : ℕ} (y : Fin n → ℝ) :
    0 < pathKernelFreeMassProduct y :=
  Finset.prod_pos fun _ _ ↦ pinnedProfileMass_pos_of_log _ _

theorem continuous_alignedPathNormalizedCofactors (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ) :
    Continuous (alignedPathNormalizedCofactors k z y) := by
  apply continuous_pi
  intro d
  exact (continuous_adjugate_apply (pathKernelAnchor k n) (Fin.last n,d)).comp
    (((continuous_openKernelFullResidual _).comp (continuous_shiftedBandMatrix z)).mul
      continuous_const |>.mul continuous_const)

theorem norm_alignedPathNormalizedCofactors_sq (k : ℕ) {n : ℕ} (z : ℂ)
    (y : Fin n → ℝ) (A : BandMatrix (k+1) (n+1)) (d : Fin (k+1)) :
    ‖alignedPathNormalizedCofactors k z y A d‖^2 =
      (pathKernelStandardizingFactor k n * pathKernelFreeMassProduct y) *
        ‖alignedPathCofactors k z y A d‖^2 := by
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let R := openKernelFullResidual (alignedPathVector k y) (shiftedBandMatrix A z)
  let s := (3 : ℝ) * ((k+1 : ℕ) : ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  change ‖kernelAnchoredRowCofactor (R * openPathAmplitudeBasis 0 μ * openKernelStandardize 0)
      (pathKernelAnchor k n) d‖^2 = _
  rw [show ‖kernelAnchoredRowCofactor (R * openPathAmplitudeBasis 0 μ * openKernelStandardize 0)
      (pathKernelAnchor k n) d‖^2 =
      ‖kernelAnchoredRowCofactor (R * openPathAmplitudeBasis 0 μ) (pathKernelAnchor k n) d‖^2 *
        pathKernelStandardizingFactor k n from
    norm_anchoredRowCofactor_mul_standardize_sq (R * openPathAmplitudeBasis 0 μ) 0 d s hs]
  rw [norm_anchoredRowCofactor_mul_amplitudeBasis_sq R 0 μ
    (fun b ↦ (pinnedProfileMass_pos_of_log _ b).le) d]
  change ‖alignedPathCofactors k z y A d‖^2 * pathKernelFreeMassProduct y *
    pathKernelStandardizingFactor k n = _
  ring

noncomputable def alignedPathNormalizedCofactorMixture (k : ℕ) {n : ℕ} (z : ℂ)
    (y : Fin n → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  let a := alignedPathNormalizedCofactors k z y
  ENNReal.ofReal θ * (∫⁻ A, ENNReal.ofReal (‖a A 0‖^2) ∂openMatrixLaw (k+1) (n+1)) +
    ((k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-θ)) *
      ∫⁻ A, ENNReal.ofReal (∑ j : Fin k, ‖a A j.succ‖^2) ∂openMatrixLaw (k+1) (n+1)

theorem alignedPathNormalizedCofactorMixture_eq (k : ℕ) {n : ℕ} (z : ℂ)
    (y : Fin n → ℝ) (θ : ℝ) :
    alignedPathNormalizedCofactorMixture k z y θ =
      ENNReal.ofReal (pathKernelStandardizingFactor k n * pathKernelFreeMassProduct y) *
        alignedPathCofactorMixture k z y θ := by
  let c := pathKernelStandardizingFactor k n * pathKernelFreeMassProduct y
  have hc : 0 ≤ c := mul_nonneg (pathKernelStandardizingFactor_pos k n).le
    (pathKernelFreeMassProduct_pos y).le
  have hC (d : Fin (k+1)) : Measurable (fun A ↦ ENNReal.ofReal (‖alignedPathCofactors k z y A d‖^2)) :=
    ENNReal.measurable_ofReal.comp (((continuous_apply d).comp
      (continuous_alignedPathCofactors k z y)).measurable.norm.pow_const 2)
  have hS : Measurable (fun A ↦ ENNReal.ofReal (∑ j : Fin k, ‖alignedPathCofactors k z y A j.succ‖^2)) := by
    apply ENNReal.measurable_ofReal.comp
    apply Finset.measurable_sum
    intro j _
    exact (((continuous_apply j.succ).comp (continuous_alignedPathCofactors k z y)).measurable.norm.pow_const 2)
  have hmul (r : ℝ) : ENNReal.ofReal ((pathKernelStandardizingFactor k n *
      pathKernelFreeMassProduct y) * r) = ENNReal.ofReal c * ENNReal.ofReal r := ENNReal.ofReal_mul hc
  unfold alignedPathNormalizedCofactorMixture alignedPathCofactorMixture
  simp only [norm_alignedPathNormalizedCofactors_sq, ← Finset.mul_sum, hmul]
  rw [lintegral_const_mul _ (hC 0), lintegral_const_mul _ hS, mul_add]
  dsimp only [c]
  ac_rfl

noncomputable def normalizedPathMassFactor {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  (∑ b : Fin (n+1), if OpenAdjacent (Fin.last n) b then μ b else 0) / ∏ b, μ b

theorem normalizedPathMassFactor_eq {n : ℕ} (y : Fin n → ℝ) :
    normalizedPathMassFactor y = openPathVertexRatio y (Fin.last n) / pathKernelFreeMassProduct y := by
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let v := alignedPathVector 0 y
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log _ _
  have hB : blockMass v = μ := funext fun b ↦ blockMass_alignedVector _ _ _ (hμ b).le
  have hS : openKernelNeighborMass v (Fin.last n) / μ (Fin.last n) = openPathVertexRatio y (Fin.last n) := by
    rw [← hB,openKernelNeighborMass_div_eq_openPathVertexRatio v (fun b ↦ by rw [hB]; exact hμ b),
      hB,pathLogMassIncrements_pinnedProfileMass]
  have hN : openKernelNeighborMass v (Fin.last n) =
      ∑ b : Fin (n+1), if OpenAdjacent (Fin.last n) b then μ b else 0 := by
    unfold openKernelNeighborMass
    rw [hB, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (OpenAdjacent (Fin.last n))) (fun b ↦ by simp) μ).symm
  change (∑ b : Fin (n+1), if OpenAdjacent (Fin.last n) b then μ b else 0) / (∏ b, μ b) = _
  rw [← hS,← hN,Fin.prod_univ_castSucc]
  change openKernelNeighborMass v (Fin.last n) / (pathKernelFreeMassProduct y * μ (Fin.last n)) = _
  rw [mul_comm,div_mul_eq_div_div]

noncomputable def normalizedPathGammaConstant (k n : ℕ) : ℝ≥0∞ :=
  kernelGammaNormalization k n * (ENNReal.ofReal (pathKernelStandardizingFactor k n))⁻¹

theorem alignedPathThetaGibbs_normalize (k : ℕ) {n : ℕ} (z : ℂ) (y : Fin n → ℝ) :
    (kernelGammaNormalization k n * ENNReal.ofReal (openPathVertexRatio y (Fin.last n))) *
      (∫⁻ θ, alignedPathAngleFactor k z y θ * alignedPathCofactorMixture k z y θ ∂kernelThetaLaw k) =
    (normalizedPathGammaConstant k n * ENNReal.ofReal (normalizedPathMassFactor y)) *
      (∫⁻ θ, alignedPathAngleFactor k z y θ * alignedPathNormalizedCofactorMixture k z y θ
        ∂kernelThetaLaw k) := by
  let s := ENNReal.ofReal (pathKernelStandardizingFactor k n)
  let p := ENNReal.ofReal (pathKernelFreeMassProduct y)
  let r := ENNReal.ofReal (openPathVertexRatio y (Fin.last n))
  let c := kernelGammaNormalization k n
  let f := alignedPathAngleFactor k z y
  let g := alignedPathCofactorMixture k z y
  have hg : Measurable g := by
    unfold g alignedPathCofactorMixture
    exact (ENNReal.measurable_ofReal.mul measurable_const).add
      ((measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id))).mul
        measurable_const)
  have hG : Measurable (fun θ ↦ f θ * g θ) := (measurable_alignedPathAngleFactor k z y).mul hg
  have he (θ : ℝ) : f θ * alignedPathNormalizedCofactorMixture k z y θ = s*p*(f θ*g θ) := by
    rw [alignedPathNormalizedCofactorMixture_eq, ENNReal.ofReal_mul (pathKernelStandardizingFactor_pos k n).le]
    change f θ * (s*p*g θ) = _
    ac_rfl
  have hs : s⁻¹ * s = 1 := ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (pathKernelStandardizingFactor_pos k n)).ne' ENNReal.ofReal_ne_top
  have hp : p⁻¹ * p = 1 := ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (pathKernelFreeMassProduct_pos y)).ne' ENNReal.ofReal_ne_top
  rw [normalizedPathMassFactor_eq,ENNReal.ofReal_div_of_pos (pathKernelFreeMassProduct_pos y)]
  change c*r*(∫⁻ θ, f θ*g θ ∂kernelThetaLaw k) =
    c*s⁻¹*(r*p⁻¹)*(∫⁻ θ, f θ*alignedPathNormalizedCofactorMixture k z y θ ∂kernelThetaLaw k)
  simp_rw [he]
  rw [lintegral_const_mul _ hG]
  calc
    _ = c*r*(s⁻¹*s)*(p⁻¹*p)*(∫⁻ θ, f θ*g θ ∂kernelThetaLaw k) := by rw [hs,hp,mul_one,mul_one]
    _ = _ := by ac_rfl

/-- In the variance-one tangent basis the only remaining prefactor
outside the cofactor expectation is the endpoint neighbor mass divided
by the product of all block masses. -/
theorem lintegral_openPinnedKernel_normalizedThetaGibbsMark {k n : ℕ} (z : ℂ)
    {H : BandVector (k+1) (n+1) → ℝ≥0∞} (hH : Measurable H)
    (hScale : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v)
    (hUnitary : ∀ (U : Fin (n+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ),
      (∀ b, U b * (U b)ᴴ = 1) → ∀ v, H (diagonalBlockMatrix U *ᵥ v) = H v) :
    let i := pathKernelAnchor k n
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, H (fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i))
        ∂openMatrixLaw (k+1) (n+1)) =
    ∫⁻ y, ((normalizedPathGammaConstant k n * ENNReal.ofReal (normalizedPathMassFactor y)) *
      (∫⁻ θ, alignedPathAngleFactor k z y θ * alignedPathNormalizedCofactorMixture k z y θ
        ∂kernelThetaLaw k)) * H (alignedPathVector k y) := by
  refine (lintegral_openPinnedKernel_thetaGibbsMark z hH hScale hUnitary).trans ?_
  exact lintegral_congr fun y ↦ congrArg (fun t : ℝ≥0∞ ↦ t * H (alignedPathVector k y))
    (alignedPathThetaGibbs_normalize k z y)

end NHBandPoisson

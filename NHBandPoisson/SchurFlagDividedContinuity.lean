module

public import NHBandPoisson.SchurFlagComplementMomentContinuity
public import NHBandPoisson.SchurFlagDividedDomination

/-! The same reciprocal Haar moment controls continuity at all diagonals. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal BigOperators Topology

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "U" => ComplexUnitary R

theorem measurable_schurFlagHaarCovarianceReciprocal (d : R ≃ Site W L) :
    Measurable (schurFlagHaarCovarianceReciprocal d) := by
  have hQ : Continuous (schurFlagUnitaryColumns (k := k) (m := m)) :=
    continuous_subtype_val.matrix_submatrix id Sum.inl
  have h (i : Fin L) : Continuous (fun u : U ↦ schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i) := by
    unfold schurFlagRingBlockCovariance schurFlagRingRawBlockCovariance flagConstraintCovariance
    exact (continuous_const (y := (1 / 3 : ℂ))).smul ((hQ.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hQ)
  let f (u : U) := ∏ i : Fin L, (schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).det.re^W
  have hf : Measurable f := Finset.measurable_fun_prod _ (fun i _ ↦
    (Complex.continuous_re.comp (h i).matrix_det).measurable.pow_const _)
  exact hf.inv.ennreal_ofReal

set_option maxHeartbeats 3600000 in
theorem continuous_schurFlagFiniteDividedDensity_of_HaarMoment (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W)
    (hHaar : (∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂complexUnitaryHaar R) ≠ ⊤) :
    Continuous (schurFlagFiniteDividedDensity d q) := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let S := schurFlagReindexedRingSupport d
  let γ := complexUnitaryHaar R
  let ν := (volume : Measure P).prod γ
  let r₀ := ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k)
  let c := ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*(k+m)))
  have hc₁ : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hN : k+m = L*W := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Site] using Fintype.card_congr d
  let C := c * schurFlagDividedDominationConstant d q
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hc₁ (schurFlagDividedDominationConstant_ne_top d q)
  let b (v : P) := ENNReal.ofReal (Real.exp (-((W:ℝ)/2)*directionLengthSq v))
  have hb : (∫⁻ v, b v) ≠ ⊤ := lintegral_gaussian_energy_ne_top _ ((W:ℝ)/2) (by positivity)
  let D (u : U) := schurFlagHaarCovarianceReciprocal d u
  let F (z : Z) (p : P × U) := schurFlagHaarDividedWeight S q σ p.2 z p.1
  let G (z : Z) (p : P × U) :=
    let Q := schurFlagUnitaryColumns p.2
    let A := schurFlagUpperOfSpectral z p.1
    ENNReal.ofReal (Real.exp (-(W:ℝ)*schurFlagRingSchurCost d Q A) /
      ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re^W) *
      schurFlagHaarDetMoment S q σ p.2 z p.1
  have hMeas (z : Z) : Measurable (F z) := by
    let J (p : P × U) : (U × Z) × P := ((p.2,z),p.1)
    have hJ : Measurable J := (measurable_snd.prodMk measurable_const).prodMk measurable_fst
    let H (p : (U × Z) × P) := schurFlagHaarDividedWeight S q σ p.1.1 p.1.2 p.2
    have hH : Measurable H := measurable_schurFlagHaarDividedWeight S q σ
    change Measurable (H ∘ J)
    exact hH.comp hJ
  have hGood : ∀ᵐ u ∂γ, ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) r).det ≠ 0 :=
    ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)
  have hνGood := quasiMeasurePreserving_snd (μ := (volume : Measure P)) (ν := γ) |>.ae hGood
  have hFG (z : Z) (p : P × U)
      (hp : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
        (schurFlagUnitaryColumns p.2) r).det ≠ 0) : F z p = c * G z p := by
    unfold F G schurFlagHaarDividedWeight
    rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q hW _ _ hp,← hN,
      mul_div_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ ((W:ℝ)/Real.pi)^(k*(k+m))),mul_assoc]
  have hD (z : Z) : schurFlagFiniteDividedDensity d q z =
      r₀ * ∫⁻ p, F z p ∂ν := by
    rw [lintegral_prod _ (hMeas z).aemeasurable]
    have hIn (v : P) : (∫⁻ u, F z (v,u) ∂γ) = c * (∫⁻ u, G z (v,u) ∂γ) := by
      rw [← lintegral_const_mul' _ _ hc₁]
      apply lintegral_congr_ae
      filter_upwards [hGood] with u hu
      exact hFG z (v,u) hu
    simp_rw [hIn]
    rw [lintegral_const_mul' _ _ hc₁]
    let I := ∫⁻ v : P, ∫⁻ u, G z (v,u) ∂γ
    change ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k *
      ((W:ℝ)/Real.pi)^(k*(k+m))) * I = r₀ * (c * I)
    rw [ENNReal.ofReal_mul (by unfold schurFlagReferenceVolumeFactor; positivity)]
    change (r₀ * c) * I = r₀ * (c * I)
    exact mul_assoc _ _ _
  have hDomMeas : Measurable (fun p : P × U ↦ C * b p.1 * D p.2) := by
    have hbM : Measurable b := (Real.continuous_exp.comp
      (continuous_directionLengthSq.const_mul (-((W:ℝ)/2)))).measurable.ennreal_ofReal
    exact (measurable_const.mul (hbM.comp measurable_fst)).mul
      ((measurable_schurFlagHaarCovarianceReciprocal d).comp measurable_snd)
  have hDomFin : (∫⁻ p : P × U, C * b p.1 * D p.2 ∂ν) ≠ ⊤ := by
    rw [lintegral_prod _ hDomMeas.aemeasurable]
    have hf (v : P) : (∫⁻ u, C * b v * D u ∂γ) =
        (C * ∫⁻ u, D u ∂γ) * b v := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)]
      let J := ∫⁻ u, D u ∂γ
      change (C * b v) * J = (C * J) * b v
      exact mul_right_comm _ _ _
    simp_rw [hf]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hHaar)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hHaar) hb
  have hDom (z : Z) : ∀ᵐ p ∂ν, F z p ≤ C * b p.1 * D p.2 := by
    filter_upwards [hνGood] with p hp
    rw [hFG z p hp]
    calc
      _ ≤ c * (schurFlagDividedDominationConstant d q * D p.2 * b p.1) := by
        gcongr
        exact schurFlagFiniteFlagWeight_le_domination d q hW p.2 z p.1 hp
      _ = _ := by unfold C; ac_rfl
  have hGCont (p : P × U)
      (hp : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
        (schurFlagUnitaryColumns p.2) r).det ≠ 0) : Continuous (fun z : Z ↦ G z p) := by
    let Q := schurFlagUnitaryColumns p.2
    let A (z : Z) := schurFlagUpperOfSpectral z p.1
    let cost (z : Z) := schurFlagRingSchurCost d Q (A z)
    let M (z : Z) := schurFlagHaarDetMoment S q σ p.2 z p.1
    let w (z : Z) := ENNReal.ofReal (Real.exp (-(W:ℝ)*cost z) /
      ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re^W)
    let j (z : Z) : Z × P := (z,p.1)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have hA : Continuous A := continuous_schurFlagUpperOfSpectral.comp hj
    let M₀ (p' : Z × P) := schurFlagHaarDetMoment S q σ p.2 p'.1 p'.2
    have hMp : Continuous M₀ := continuous_schurFlagHaarDetMoment_of_fullRank d q hW σ p.2 hp
    have hM : Continuous M := by
      change Continuous (M₀ ∘ j)
      exact hMp.comp hj
    have hCost : Continuous cost := (continuous_schurFlagRingSchurCost_fixedFrame d Q).comp hA
    have hw : Continuous w := ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp (hCost.const_mul (-(W:ℝ)))).div_const _)
    have hf (z : Z) : M z ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (schurFlagComplementGaussianMoment_ne_top _ _ _) ENNReal.ofReal_ne_top)
      (schurFlagHaarDetMoment_le_poly_cost d q hW σ p.2 z p.1 hp)
    change Continuous (fun z ↦ w z * M z)
    exact hw.ennreal_mul hM (fun z ↦ Or.inr (hf z)) (fun _ ↦ Or.inr ENNReal.ofReal_ne_top)
  have hCont : Continuous (fun z : Z ↦ ∫⁻ p, F z p ∂ν) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact tendsto_lintegral_filter_of_dominated_convergence (fun p ↦ C * b p.1 * D p.2)
      (Eventually.of_forall hMeas) (Eventually.of_forall hDom) hDomFin
      (hνGood.mono fun p hp ↦ by
        simp_rw [hFG _ p hp]
        exact ((ENNReal.continuous_const_mul hc₁).comp (hGCont p hp)).tendsto z)
  change Continuous (fun z : Z ↦ schurFlagFiniteDividedDensity d q z)
  simp_rw [hD]
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp hCont

end NHBandPoisson

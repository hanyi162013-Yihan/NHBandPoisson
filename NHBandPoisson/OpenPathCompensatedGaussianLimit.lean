module

public import NHBandPoisson.OpenPathCompensatedLaplaceLimit
public import NHBandPoisson.OpenPathFlatEndpointVariance
public import NHBandPoisson.GaussianPrecisionDensity
public import NHBandPoisson.EuclideanGaussianDensity

/-! The normalized compensated open Gibbs densities converge in total
variation to the Gaussian with the exact flat precision. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal Matrix

namespace NHBandPoisson

theorem integrable_scaledOpenPathCompensatedDensity {n : ℕ} {q r W L : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hW : 1 ≤ W)
    (hGap : L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt W)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H)
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|) :
    Integrable (scaledOpenPathCompensatedDensity q r W H) := by
  refine (integrable_openPathLaplaceEnvelope hq' n).mono'
    (measurable_scaledOpenPathCompensatedDensity q r W hH).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  have hn : 0 ≤ scaledOpenPathCompensatedDensity q r W H x := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hn]
  exact scaledOpenPathCompensatedDensity_le_envelope hq hq' hr hr' hW hGap hLip x

def scaledOpenPathCompensatedProbabilityLaw {n : ℕ} (q r W : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
    (hI : Integrable (scaledOpenPathCompensatedDensity q r W H)) :
    ProbabilityMeasure (Fin (n + 1) → ℝ) :=
  normalizedPositiveDensityLaw volume (scaledOpenPathCompensatedDensity q r W H)
    (measurable_scaledOpenPathCompensatedDensity q r W hH) hI (fun _ ↦ Real.exp_pos _)

theorem exists_openPathFlatQuadraticIncrementLaw_ofLp_density {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    ∃ c > (0 : ℝ), (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (c * openPathFlatGaussianWeight q x)) := by
  let I := Fin (n + 1)
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  let A := openPathFlatPrecision q n
  have hA := posDef_openPathFlatPrecision hq hq' n
  let _ : Invertible A := hA.isUnit.invertible
  have hInv : A⁻¹⁻¹ = A := Matrix.inv_inv_of_invertible A
  obtain ⟨c, hc, hG⟩ := exists_multivariateGaussian_zero_eq_precisionDensity hA.inv
  have he : MeasurePreserving e (volume : Measure (I → ℝ)) (volume : Measure (EuclideanSpace ℝ I)) :=
    PiLp.volume_preserving_toLp I
  have hRev : MeasurePreserving e.symm (volume : Measure (EuclideanSpace ℝ I)) (volume : Measure (I → ℝ)) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [← he.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp
  let w (x : I → ℝ) := ENNReal.ofReal (c * openPathFlatGaussianWeight q x)
  have hw : Measurable w :=
    ((measurable_openPathFlatGaussianWeight q n).const_mul c).ennreal_ofReal
  refine ⟨c, hc, ?_⟩
  change multivariateGaussian (0 : EuclideanSpace ℝ I) A⁻¹ =
    (volume : Measure (EuclideanSpace ℝ I)).withDensity
      (fun x ↦ ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ A⁻¹⁻¹ *ᵥ x) / 2))) at hG
  rw [hInv] at hG
  change (multivariateGaussian (0 : EuclideanSpace ℝ I) (1⁻¹ • A⁻¹)).map e.symm = volume.withDensity w
  have hD : (fun x : EuclideanSpace ℝ I ↦ ENNReal.ofReal (c * Real.exp (-(x ⬝ᵥ A *ᵥ x) / 2))) =
      w ∘ e.symm := rfl
  rw [inv_one, one_smul, hG, hD]
  exact map_withDensity_comp_of_measurePreserving hRev hw

theorem integrable_openPathFlatGaussianWeight {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    Integrable (openPathFlatGaussianWeight (n := n) q) := by
  let g := openPathFlatGaussianWeight (n := n) q
  obtain ⟨c, hc, he⟩ := exists_openPathFlatQuadraticIncrementLaw_ofLp_density hq hq' n
  let μ := openPathFlatQuadraticIncrementLaw q 1 n
  let M := μ.map (fun x ↦ x.ofLp)
  let _ : IsProbabilityMeasure μ := by unfold μ openPathFlatQuadraticIncrementLaw; infer_instance
  have hF : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurable
  let _ : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  let f (x : Fin (n + 1) → ℝ) := ENNReal.ofReal (c * g x)
  have hf : Measurable f := ((measurable_openPathFlatGaussianWeight q n).const_mul c).ennreal_ofReal
  have hE := congrArg (fun N : Measure (Fin (n + 1) → ℝ) ↦ N univ) he
  change M univ = volume.withDensity f univ at hE
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hE
  have hI := integrable_toReal_of_lintegral_ne_top hf.aemeasurable (hE ▸ ENNReal.one_ne_top)
  have hJ : Integrable (fun x ↦ c * g x) := hI.congr
    (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.exp_pos _).le))
  refine (hJ.const_mul c⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  change c⁻¹ * (c * g x) = g x
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) (hI : Integrable (openPathFlatGaussianWeight (n := n) q)) :
    (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp) =
      (normalizedPositiveDensityLaw volume (openPathFlatGaussianWeight q)
        (measurable_openPathFlatGaussianWeight q n) hI (fun _ ↦ Real.exp_pos _) : Measure (Fin (n + 1) → ℝ)) := by
  let f := openPathFlatGaussianWeight (n := n) q
  let Z := ∫ x, f x
  let μ := openPathFlatQuadraticIncrementLaw q 1 n
  have hM : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurable
  let _ : IsProbabilityMeasure μ := by unfold μ openPathFlatQuadraticIncrementLaw; infer_instance
  let G := μ.map (fun x ↦ x.ofLp)
  let _ : IsProbabilityMeasure G := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  obtain ⟨c, hc, hG⟩ := exists_openPathFlatQuadraticIncrementLaw_ofLp_density hq hq' n
  change G = volume.withDensity (fun x ↦ ENNReal.ofReal (c * f x)) at hG
  have hMass := congrArg (fun ν : Measure (Fin (n + 1) → ℝ) ↦ ν univ) hG
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul c) (ae_of_all _ fun x ↦ mul_nonneg hc.le (Real.exp_pos _).le),
    integral_const_mul] at hMass
  have hZ₀ : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h := congrArg ENNReal.toReal hMass
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (mul_nonneg hc.le hZ₀)] at h
  change 1 = c * Z at h
  have hZ : Z ≠ 0 := by intro he; rw [he, mul_zero] at h; exact one_ne_zero h
  have hC : c = Z⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hZ).mpr h.symm
  change G = volume.withDensity (fun x ↦ ENNReal.ofReal (f x / Z))
  rw [hG, hC]
  congr 1
  funext x
  rw [div_eq_mul_inv, mul_comm]

/-- A fixed open chain has a total variation Gaussian limit at
square-root-width scale under every uniformly controlled log tilt. -/
theorem tendsto_tvDist_scaledOpenPathCompensatedProbabilityLaw_gaussian
    {n : ℕ} {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k) (hWidth : Tendsto W atTop atTop)
    (hGap : ∀ k, L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt (W k))
    (H : ℕ → (Fin (n + 1) → ℝ) → ℝ) (hH : ∀ k, Measurable (H k))
    (hLip : ∀ k y, |H k y - H k 0| ≤ L * ∑ i, |y i|) :
    let hI (k : ℕ) := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' (hW k) (hGap k) (hH k) (hLip k)
    Tendsto (fun k ↦ tvDist
      (scaledOpenPathCompensatedProbabilityLaw q r (W k) (H k) (hH k) (hI k) : Measure (Fin (n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  intro hI
  let F (k : ℕ) := scaledOpenPathCompensatedDensity q r (W k) (H k)
  let f := openPathFlatGaussianWeight (n := n) q
  let B := openPathLaplaceEnvelope (n := n) q
  have hq₁ : q < 1 := by linarith only [hq']
  have hB : Integrable B := integrable_openPathLaplaceEnvelope hq' n
  have hBound (k : ℕ) (x : Fin (n + 1) → ℝ) : F k x ≤ B x :=
    scaledOpenPathCompensatedDensity_le_envelope hq hq' hr hr' (hW k) (hGap k) (hLip k) x
  have hPoint (x : Fin (n + 1) → ℝ) : Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) :=
    tendsto_scaledOpenPathCompensatedDensity q r L W (fun k ↦ zero_lt_one.trans_le (hW k)) hWidth H hLip x
  have hf : Measurable f := measurable_openPathFlatGaussianWeight q n
  have hfI : Integrable f := integrable_openPathFlatGaussianWeight hq hq₁ n
  rw [openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq₁ n hfI]
  exact tendsto_tvDist_normalizedPositiveDensityLaw_of_dominated volume F f B hB
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun k ↦ measurable_scaledOpenPathCompensatedDensity q r (W k) (hH k)) hf hI hfI
    (fun _ _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _) (Eventually.of_forall hBound) hPoint

end NHBandPoisson

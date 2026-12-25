module

public import NHBandPoisson.GinibreCayleyMeasureTranslation
public import NHBandPoisson.GinibreCayleyUnitaryReadout
public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The invariant Cayley density normalizes to the unitary Haar probability. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (F × F → ℝ)

private theorem continuousAt_ginibreCayleyDensity_coords_zero :
    ContinuousAt (fun x : V ↦ ginibreCayleyDensity (ginibreHermitianCoordinateMap k x)) 0 := by
  have h := (continuous_ginibreCayleyDenominator_coords (k:=k)).matrix_det.norm.pow (2*k)
  have h0 : ‖(ginibreCayleyDenominator (ginibreHermitianCoordinateMap k 0)).det‖^(2*k) ≠ 0 := by
    simp [ginibreCayleyDenominator]
  exact h.continuousAt.inv₀ h0

private theorem exists_ginibreCayleyCoordinateMeasure_ball_lt_top :
    ∃ r : ℝ, 0<r ∧ ginibreCayleyCoordinateMeasure k (Metric.ball (0:V) r)<⊤ := by
  let ρ (x : V) := ginibreCayleyDensity (ginibreHermitianCoordinateMap k x)
  have h0 : ρ 0=1 := by simp [ρ,ginibreCayleyDensity,ginibreCayleyDenominator]
  have hc : ContinuousAt ρ (0:V) := continuousAt_ginibreCayleyDensity_coords_zero
  have hNear : ∀ᶠ x : V in 𝓝 (0:V), ρ x<2 := hc.eventually (Iio_mem_nhds (by rw [h0]; norm_num))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨r,hr,?_⟩
  rw [ginibreCayleyCoordinateMeasure,withDensity_apply _ Metric.isOpen_ball.measurableSet]
  calc
    _ ≤ ∫⁻ _ in Metric.ball (0:V) r, ENNReal.ofReal 2 := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro x hx
      exact ENNReal.ofReal_le_ofReal (h x hx).le
    _ = ENNReal.ofReal 2*(volume : Measure V) (Metric.ball (0:V) r) := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem ginibreCayleyUnitaryMeasure_finite (k₀ : ℕ) :
    IsFiniteMeasure (ginibreCayleyUnitaryMeasure k₀) := by
  let ν := ginibreCayleyUnitaryMeasure k₀
  let C := @ginibreCayleyCoordinateUnitary k₀
  let R := @ginibreUnitaryCayleyReadout k₀
  obtain ⟨r,hr,h⟩ := exists_ginibreCayleyCoordinateMeasure_ball_lt_top (k:=k₀)
  have hc : ContinuousAt R (1:ComplexUnitary (Fin k₀)) := continuousAt_ginibreUnitaryCayleyReadout_one
  have h0 : R 1=0 := ginibreUnitaryCayleyReadout_one
  have hO : R ⁻¹' Metric.ball 0 r ∈ 𝓝 (1:ComplexUnitary (Fin k₀)) :=
    hc (h0 ▸ Metric.ball_mem_nhds _ hr)
  obtain ⟨O,hSub,hOpen,hOne⟩ := mem_nhds_iff.mp hO
  have hVol : ν O<⊤ := by
    change Measure.map C (ginibreCayleyCoordinateMeasure k₀) O<⊤
    rw [Measure.map_apply measurable_ginibreCayleyCoordinateUnitary hOpen.measurableSet]
    apply (measure_mono ?_).trans_lt h
    intro x hx
    have h' := hSub hx
    change ginibreUnitaryCayleyReadout (ginibreCayleyCoordinateUnitary x) ∈ Metric.ball 0 r at h'
    rwa [ginibreUnitaryCayleyReadout_leftInverse x] at h'
  let : Measure.IsMulLeftInvariant ν := ginibreCayleyUnitaryMeasure_isMulLeftInvariant k₀
  let : IsLocallyFiniteMeasure ν := ⟨fun u ↦ by
    let S := (fun t ↦ u⁻¹*t) ⁻¹' O
    refine ⟨S, ?_, ?_⟩
    · exact (hOpen.preimage (continuous_const.mul continuous_id)).mem_nhds
        (by change u⁻¹*u ∈ O; simpa using hOne)
    · change ν ((fun t ↦ u⁻¹*t) ⁻¹' O)<⊤
      rw [measure_preimage_mul]
      exact hVol⟩
  exact inferInstanceAs (IsFiniteMeasure ν)

theorem ginibreCayleyCoordinateDensity_pos (x : V) : 0<ginibreCayleyCoordinateDensity x := by
  let H := ginibreHermitianCoordinateMap k x
  have hH : H.IsHermitian := by
    dsimp only [H]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  have h := norm_pos_iff.mpr (isUnit_det_ginibreCayleyDenominator H hH).ne_zero
  unfold ginibreCayleyCoordinateDensity ginibreCayleyDensity
  exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos h _))

theorem ginibreCayleyUnitaryMeasure_univ_ne_zero (k₀ : ℕ) :
    ginibreCayleyUnitaryMeasure k₀ univ≠0 := by
  intro h
  unfold ginibreCayleyUnitaryMeasure at h
  rw [Measure.map_apply measurable_ginibreCayleyCoordinateUnitary MeasurableSet.univ,
    Set.preimage_univ,ginibreCayleyCoordinateMeasure,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hAE := (lintegral_eq_zero_iff measurable_ginibreCayleyCoordinateDensity).mp h
  have hFalse := hAE.mono fun x hx ↦ (ginibreCayleyCoordinateDensity_pos x).ne' hx
  have hNull := ae_iff.mp hFalse
  simp only [not_false_eq_true,Set.ofPred_true] at hNull
  exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure (Fin k₀ × Fin k₀ → ℝ)))) hNull

theorem ginibreCayleyUnitaryMeasure_eq_haar (k₀ : ℕ) :
    ginibreCayleyUnitaryMeasure k₀ =
      ginibreCayleyUnitaryMeasure k₀ univ • complexUnitaryHaar (Fin k₀) := by
  let ν := ginibreCayleyUnitaryMeasure k₀
  let μ := complexUnitaryHaar (Fin k₀)
  let : Measure.IsMulLeftInvariant ν := ginibreCayleyUnitaryMeasure_isMulLeftInvariant k₀
  let : IsFiniteMeasure ν := ginibreCayleyUnitaryMeasure_finite k₀
  let : Measure.IsHaarMeasure μ := by
    dsimp only [μ]
    rw [complexUnitaryHaar_eq_haarMeasure]
    infer_instance
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hMass := congrArg (fun m : Measure (ComplexUnitary (Fin k₀)) ↦ m Set.univ) h
  have hMass' : ν univ=((ν.haarScalarFactor μ : ℝ≥0) : ℝ≥0∞) := by
    change ν univ=((ν.haarScalarFactor μ : ℝ≥0) : ℝ≥0∞) * μ univ at hMass
    have hμ : μ univ=1 := measure_univ
    rwa [hμ,mul_one] at hMass
  rw [hMass']
  exact h

theorem measure_ginibreCayleyImage_haar (k₀ : ℕ) (s : Set (Fin k₀ × Fin k₀ → ℝ))
    (hs : MeasurableSet s) :
    complexUnitaryHaar (Fin k₀) (ginibreCayleyCoordinateUnitary '' s) =
      (ginibreCayleyUnitaryMeasure k₀ univ)⁻¹ * ginibreCayleyCoordinateMeasure k₀ s := by
  let ν := ginibreCayleyUnitaryMeasure k₀
  let μ := complexUnitaryHaar (Fin k₀)
  let S := ginibreCayleyCoordinateUnitary '' s
  have hEmbed := measurableEmbedding_ginibreCayleyCoordinateUnitary (k:=k₀)
  have hMap : ν S=ginibreCayleyCoordinateMeasure k₀ s := by
    unfold ν S ginibreCayleyUnitaryMeasure
    rw [Measure.map_apply hEmbed.measurable (hEmbed.measurableSet_image.mpr hs),
      hEmbed.injective.preimage_image]
  have hEq : ν S=ν univ*μ S := by
    have h := congrArg (fun m : Measure (ComplexUnitary (Fin k₀)) ↦ m S)
      (ginibreCayleyUnitaryMeasure_eq_haar k₀)
    exact h
  let : IsFiniteMeasure ν := ginibreCayleyUnitaryMeasure_finite k₀
  change μ S=(ν univ)⁻¹*ginibreCayleyCoordinateMeasure k₀ s
  rw [← hMap,hEq,← mul_assoc,ENNReal.inv_mul_cancel (ginibreCayleyUnitaryMeasure_univ_ne_zero k₀)
    (measure_ne_top ν univ),one_mul]

end NHBandPoisson

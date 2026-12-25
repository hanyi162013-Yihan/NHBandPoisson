module

public import NHBandPoisson.PoissonNearestSmallGapDominatedLimit
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The conditional law of distinct nearest atoms in polar coordinates,
with their positive radius difference divided by center separation. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem map_withDensity_comp_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (fun x ↦ g (f x))).map f = (μ.map f).withDensity g := by
  apply Measure.ext_of_lintegral
  intro h hh
  have hComp : Measurable (fun x ↦ h (f x)) := hh.comp hf
  have hDens : Measurable (fun x ↦ g (f x)) := hg.comp hf
  rw [lintegral_map hh hf, lintegral_withDensity_eq_lintegral_mul _ hDens hComp,
    lintegral_withDensity_eq_lintegral_mul _ hg hh, lintegral_map (hg.mul hh) hf]
  rfl

theorem measurable_complexPolar : Measurable (Complex.polarCoord : ℂ → ℝ × ℝ) := by
  have h : (Complex.polarCoord : ℂ → ℝ × ℝ) = fun z ↦ (‖z‖, Complex.arg z) :=
    funext Complex.polarCoord_apply
  rw [h]
  exact continuous_norm.measurable.prodMk Complex.measurable_arg

namespace PlanarPoissonSample

def nearestPairGapCoordinates (r : ℝ) (p : ℂ × ℂ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let u := Complex.polarCoord p.1
  let v := Complex.polarCoord p.2
  (u, ((v.1-u.1)/r, v.2))

theorem measurable_nearestPairGapCoordinates (r : ℝ) : Measurable (nearestPairGapCoordinates r) := by
  unfold nearestPairGapCoordinates
  exact (measurable_complexPolar.comp measurable_fst).prodMk
    ((((measurable_fst.comp (measurable_complexPolar.comp measurable_snd)).sub
      (measurable_fst.comp (measurable_complexPolar.comp measurable_fst))).div_const r).prodMk
      (measurable_snd.comp (measurable_complexPolar.comp measurable_snd)))

theorem nearestPairGapCoordinates_gapPoint_eq {r : ℝ} (hr : 0 < r) {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ polarPairPositiveRadii) : nearestPairGapCoordinates r (nearestPairGapPoint r p) = p := by
  have h₁ : p.1 ∈ Complex.polarCoord.target := hp.1
  have h₂ : (p.1.1+r*p.2.1, p.2.2) ∈ Complex.polarCoord.target :=
    ⟨add_pos hp.1.1 (mul_pos hr hp.2.1), hp.2.2⟩
  unfold nearestPairGapCoordinates nearestPairGapPoint
  rw [Complex.polarCoord.right_inv h₁, Complex.polarCoord.right_inv h₂]
  have h : (p.1.1+r*p.2.1-p.1.1)/r = p.2.1 := by
    field_simp [hr.ne']
    ring
  change (p.1, ((p.1.1+r*p.2.1-p.1.1)/r, p.2.2)) = p
  rw [h]

set_option maxHeartbeats 16500000 in
theorem map_gapPoint_withDensity_nearestPairGapDensity {r : ℝ} (hr : 0 < r) :
    (((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii).withDensity
      (fun p ↦ ENNReal.ofReal (nearestPairGapDensity r p))).map (nearestPairGapPoint r) =
      ENNReal.ofReal r⁻¹ •
        (volume : Measure (ℂ × ℂ)).withDensity (fun p ↦ ENNReal.ofReal (distinctNearestPairDensity 0 (r : ℂ) p)) := by
  let D := polarPairPositiveRadii
  let S := {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1}
  let μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict D
  let A := polarPairGapRescale r
  let B := Prod.map (Complex.polarCoord.symm : ℝ × ℝ → ℂ) Complex.polarCoord.symm
  let J := nearestPairGapPoint r
  let W (p : (ℝ × ℝ) × (ℝ × ℝ)) := ENNReal.ofReal p.1.1 * ENNReal.ofReal p.2.1
  let F (p : ℂ × ℂ) := ENNReal.ofReal (distinctNearestPairDensity 0 (r : ℂ) p)
  let G (p : (ℝ × ℝ) × (ℝ × ℝ)) := W p * F (B p)
  let c := ENNReal.ofReal r⁻¹
  have hA : Measurable A := measurable_polarPairGapRescale r
  have hB : Measurable B := measurePreserving_complexPolarPairSymm.measurable
  have hW : Measurable W := ((measurable_fst.comp measurable_fst).ennreal_ofReal).mul
    ((measurable_fst.comp measurable_snd).ennreal_ofReal)
  have hF : Measurable F := (measurable_distinctNearestPairDensity 0 (r : ℂ)).ennreal_ofReal
  have hG : Measurable G := hW.mul (hF.comp hB)
  have hJ : J = B ∘ A := rfl
  have hD : MeasurableSet D := measurableSet_polarPairPositiveRadii
  have hS : MeasurableSet S := measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hBase : μ.map A = c • μ.restrict S := by
    rw [show A = polarPairGapRescale r from rfl, show μ = volume.restrict D from rfl,
      map_restrict_volume_polarPairGapRescale hr, Measure.restrict_restrict hS, inter_comm S D]
    rfl
  have hWeight : μ.withDensity W =
      (polarRadiusMeasure.prod polarAngleMeasure).prod (polarRadiusMeasure.prod polarAngleMeasure) := by
    let P := ((volume : Measure ℝ).restrict (Ioi 0)).prod polarAngleMeasure
    have hP : polarRadiusMeasure.prod polarAngleMeasure = P.withDensity (fun p ↦ ENNReal.ofReal p.1) :=
      prod_withDensity_left ENNReal.measurable_ofReal
    have hPμ : μ = P.prod P := restrict_volume_polarPairPositiveRadii
    have hM : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) := measurable_fst.ennreal_ofReal
    rw [hP, prod_withDensity hM hM, ← hPμ]
  have hDensity : μ.withDensity G = (μ.withDensity W).withDensity (fun p ↦ F (B p)) :=
    withDensity_mul μ hW (hF.comp hB)
  have hSupport : μ.withDensity G = (μ.restrict S).withDensity G := by
    rw [← withDensity_indicator hS]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hD] with p hp
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have h₁ : ‖Complex.polarCoord.symm p.1‖ = p.1.1 :=
        (Complex.norm_polarCoord_symm p.1).trans (abs_of_pos hp.1.1)
      have h₂ : ‖Complex.polarCoord.symm p.2‖ = p.2.1 :=
        (Complex.norm_polarCoord_symm p.2).trans (abs_of_pos hp.2.1)
      have hNo : B p ∉ distinctNearestPairEligible 0 (r : ℂ) := by
        intro he
        have hL : dist (Complex.polarCoord.symm p.1) 0 < dist (Complex.polarCoord.symm p.2) 0 := he.1
        rw [dist_zero_right, dist_zero_right, h₁, h₂] at hL
        exact h hL
      show W p * ENNReal.ofReal (distinctNearestPairDensity 0 (r : ℂ) (B p)) = 0
      rw [distinctNearestPairDensity, indicator_of_notMem hNo, ENNReal.ofReal_zero, mul_zero]
  have hPolar : (μ.withDensity G).map B = (volume : Measure (ℂ × ℂ)).withDensity F := by
    rw [hDensity, map_withDensity_comp_measurable _ hB hF, hWeight,
      measurePreserving_complexPolarPairSymm.map_eq]
  have hPull : μ.withDensity (fun p ↦ ENNReal.ofReal (nearestPairGapDensity r p)) =
      μ.withDensity (fun p ↦ G (A p)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hD] with p hp
    have hρ : 0 < p.1.1 := hp.1.1
    have hσ : 0 < p.1.1+r*p.2.1 := add_pos hρ (mul_pos hr hp.2.1)
    change ENNReal.ofReal (p.1.1 * (p.1.1+r*p.2.1) * distinctNearestPairDensity 0 (r : ℂ) (B (A p))) =
      (ENNReal.ofReal p.1.1 * ENNReal.ofReal (p.1.1+r*p.2.1)) * F (B (A p))
    rw [ENNReal.ofReal_mul (mul_nonneg hρ.le hσ.le), ENNReal.ofReal_mul hρ.le]
  change (μ.withDensity (fun p ↦ ENNReal.ofReal (nearestPairGapDensity r p))).map J = _
  rw [hPull, hJ, ← Measure.map_map hB hA, map_withDensity_comp_measurable _ hA hG, hBase,
    withDensity_smul_measure, Measure.map_smul _ hB.aemeasurable, ← hSupport, hPolar]

set_option maxHeartbeats 9500000 in
theorem map_nearestPairGapCoordinates_withDensity_distinctNearest {r : ℝ} (hr : 0 < r) :
    ((volume : Measure (ℂ × ℂ)).withDensity (fun p ↦ ENNReal.ofReal (distinctNearestPairDensity 0 (r : ℂ) p))).map
        (nearestPairGapCoordinates r) =
      ENNReal.ofReal r • (((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii).withDensity
        (fun p ↦ ENNReal.ofReal (nearestPairGapDensity r p))) := by
  let μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii
  let ν := μ.withDensity (fun p ↦ ENNReal.ofReal (nearestPairGapDensity r p))
  let η := (volume : Measure (ℂ × ℂ)).withDensity
    (fun p ↦ ENNReal.ofReal (distinctNearestPairDensity 0 (r : ℂ) p))
  let J := nearestPairGapPoint r
  let K := nearestPairGapCoordinates r
  have hJ : Measurable J :=
    measurePreserving_complexPolarPairSymm.measurable.comp (measurable_polarPairGapRescale r)
  have hK : Measurable K := measurable_nearestPairGapCoordinates r
  have hMeasure : ν.map J = ENNReal.ofReal r⁻¹ • η := map_gapPoint_withDensity_nearestPairGapDensity hr
  have hC : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hE : η = ENNReal.ofReal r • ν.map J := by
    rw [hMeasure, smul_smul, hC, one_smul]
  have hAE : K ∘ J =ᵐ[ν] id := by
    apply EventuallyEq.filter_mono _ (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_polarPairPositiveRadii] with p hp
    exact nearestPairGapCoordinates_gapPoint_eq hr hp
  change η.map K = ENNReal.ofReal r • ν
  rw [hE, Measure.map_smul _ hK.aemeasurable, Measure.map_map hK hJ, Measure.map_congr hAE, Measure.map_id]

theorem map_cond_law_nearestPairGapCoordinates_eq_withDensity {r : ℝ} (hr : 0 < r) :
    (ProbabilityTheory.cond law (distinctNearestPairEvent 0 (r : ℂ))).map
        (nearestPairGapCoordinates r ∘ nearestPairAt 0 (r : ℂ)) =
      ((law (distinctNearestPairEvent 0 (r : ℂ)))⁻¹ * ENNReal.ofReal r) •
        (((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii).withDensity
          (fun p ↦ ENNReal.ofReal (nearestPairGapDensity r p))) := by
  rw [← Measure.map_map (measurable_nearestPairGapCoordinates r) (measurable_nearestPairAt _ _),
    map_cond_law_distinctNearestPair_eq_withDensity,
    Measure.map_smul _ (measurable_nearestPairGapCoordinates r).aemeasurable,
    map_nearestPairGapCoordinates_withDensity_distinctNearest hr, smul_smul]

end PlanarPoissonSample

end NHBandPoisson

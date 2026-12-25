module

public import NHBandPoisson.PoissonRadialDirectionMarks
public import NHBandPoisson.RadialAreaCountLimit

/-! The radial-area coordinate and direction can be stored together in
a planar counting measure so that the transformation remains proper and
continuous, including at the origin. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem coe_planarDirection_of_ne_zero {z : ℂ} (hz : z≠0) :
    (planarDirection z : ℂ)=‖z‖⁻¹ • z := by
  let v : ({0}ᶜ : Set ℂ) := ⟨z,hz⟩
  change (planarDirection v.val : ℂ)=‖v.val‖⁻¹ • v.val
  rw [planarDirection_subtype_val,homeomorphUnitSphereProd_apply_fst_coe]

theorem planarDirection_smul_of_pos {c : ℝ} (hc : 0<c) (z : ℂ) :
    planarDirection (c • z)=planarDirection z := by
  by_cases hz : z=0
  · subst z
    rw [smul_zero]
  apply Subtype.ext
  rw [coe_planarDirection_of_ne_zero (smul_ne_zero hc.ne' hz),coe_planarDirection_of_ne_zero hz,
    norm_smul,Real.norm_of_nonneg hc.le,smul_smul]
  congr 1
  field_simp [hc.ne',(norm_pos_iff.mpr hz).ne']

def markedRadialAreaLocation (z : ℂ) : ℂ := (Real.pi*‖z‖) • z

theorem continuous_markedRadialAreaLocation : Continuous markedRadialAreaLocation :=
  (continuous_const.mul continuous_norm).smul continuous_id

theorem norm_markedRadialAreaLocation (z : ℂ) : ‖markedRadialAreaLocation z‖=radialArea z := by
  rw [markedRadialAreaLocation,norm_smul,Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (norm_nonneg _)),
    radialArea,pow_two,mul_assoc]

theorem isProperMap_markedRadialAreaLocation : IsProperMap markedRadialAreaLocation := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_markedRadialAreaLocation,?_⟩
  intro K hK
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_ball_lt 0 (0:ℂ)
  apply (isCompact_closedBall (0:ℂ) (Real.sqrt (R/Real.pi))).of_isClosed_subset
    (hK.isClosed.preimage continuous_markedRadialAreaLocation)
  intro z hz
  rw [← radialArea_preimage_Iic hR.le]
  have h := mem_ball.mp (hKR hz)
  rw [dist_zero_right,norm_markedRadialAreaLocation] at h
  exact h.le

def markedRadialAreaCoordinates (z : ℂ) : PlanarDirection × ℝ := (planarDirection z,‖z‖)

theorem measurable_markedRadialAreaCoordinates : Measurable markedRadialAreaCoordinates :=
  measurable_planarDirection.prodMk continuous_norm.measurable

theorem markedRadialAreaCoordinates_comp_location :
    markedRadialAreaCoordinates ∘ markedRadialAreaLocation=radialDirectionCoordinates := by
  funext z
  apply Prod.ext
  · change planarDirection ((Real.pi*‖z‖) • z)=planarDirection z
    by_cases hz : z=0
    · subst z
      rw [smul_zero]
    · exact planarDirection_smul_of_pos (mul_pos Real.pi_pos (norm_pos_iff.mpr hz)) z
  · exact norm_markedRadialAreaLocation z

def markedRadialAreaConfiguration : PlanarVagueMeasure → PlanarVagueMeasure :=
  PlanarVagueMeasure.mapProper isProperMap_markedRadialAreaLocation

theorem continuous_markedRadialAreaConfiguration : Continuous markedRadialAreaConfiguration :=
  PlanarVagueMeasure.continuous_mapProper isProperMap_markedRadialAreaLocation

theorem map_markedRadialAreaConfiguration_measure (p : PlanarVagueMeasure) :
    (markedRadialAreaConfiguration p).measure.map markedRadialAreaCoordinates=p.measure.map radialDirectionCoordinates := by
  change (p.measure.map markedRadialAreaLocation).map markedRadialAreaCoordinates=_
  rw [Measure.map_map measurable_markedRadialAreaCoordinates continuous_markedRadialAreaLocation.measurable,
    markedRadialAreaCoordinates_comp_location]

def unitMarkedRadialAreaPoissonLaw : ProbabilityMeasure PlanarVagueMeasure :=
  unitPlanarPoissonLaw.map markedRadialAreaConfiguration

def markedRadialAreaPointProcessLaw {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) : ProbabilityMeasure PlanarVagueMeasure :=
  (scaledBandSpectralPointProcessLaw μ s z).map markedRadialAreaConfiguration

theorem tendsto_markedRadialAreaPointProcessLaw
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ (W n) (L n)) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw)) :
    Tendsto (fun n ↦ markedRadialAreaPointProcessLaw (μ (W n) (L n)) (s n) (z n))
      atTop (𝓝 unitMarkedRadialAreaPoissonLaw) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_markedRadialAreaConfiguration

def BulkMarkedRadialAreaPointProcessLimit
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ markedRadialAreaPointProcessLaw (μ (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 unitMarkedRadialAreaPoissonLaw)

def markedRadialAreaWindow (B : Set ℝ) (p : PlanarVagueMeasure) : Measure (PlanarDirection × ℝ) :=
  (p.measure.restrict ((fun z : ℂ ↦ ‖z‖) ⁻¹' B)).map markedRadialAreaCoordinates

theorem measurable_markedRadialAreaWindow {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (markedRadialAreaWindow B) :=
  (Measure.measurable_map _ measurable_markedRadialAreaCoordinates).comp
    (PlanarVagueMeasure.measurable_measure_restrict (continuous_norm.measurable hB))

theorem markedRadialAreaWindow_configuration {B : Set ℝ} (hB : MeasurableSet B) (p : PlanarVagueMeasure) :
    markedRadialAreaWindow B (markedRadialAreaConfiguration p)=
      (p.measure.restrict (radialArea ⁻¹' B)).map radialDirectionCoordinates := by
  ext D hD
  change ((p.measure.map markedRadialAreaLocation).restrict ((fun z : ℂ ↦ ‖z‖) ⁻¹' B)).map
    markedRadialAreaCoordinates D = _
  rw [Measure.map_apply measurable_markedRadialAreaCoordinates hD,
    Measure.restrict_apply (measurable_markedRadialAreaCoordinates hD),
    Measure.map_apply continuous_markedRadialAreaLocation.measurable
      ((measurable_markedRadialAreaCoordinates hD).inter (continuous_norm.measurable hB)),
    Measure.map_apply measurable_radialDirectionCoordinates hD,
    Measure.restrict_apply (measurable_radialDirectionCoordinates hD)]
  congr 1
  have hNorm : (fun z : ℂ ↦ ‖z‖) ∘ markedRadialAreaLocation=radialArea :=
    funext norm_markedRadialAreaLocation
  rw [preimage_inter,← preimage_comp,markedRadialAreaCoordinates_comp_location,← preimage_comp,hNorm]

theorem unitMarkedRadialAreaPoissonLaw_window_eq {B : Set ℝ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (hPos : radialAreaLebesgue B≠0) :
    (unitMarkedRadialAreaPoissonLaw : Measure PlanarVagueMeasure).map (markedRadialAreaWindow B)=
      ((poissonMeasure (radialAreaLebesgue B).toNNReal).prod
        (Measure.infinitePi (fun _ : ℕ ↦
          uniformPlanarDirectionLaw.prod ((radialAreaLebesgue B)⁻¹ • radialAreaLebesgue.restrict B)))).map
        FinitePlanarPoisson.prefixCountingMeasure := by
  change ((PlanarPoissonSample.law.map PlanarPoissonSample.configuration).map markedRadialAreaConfiguration).map
    (markedRadialAreaWindow B)=_
  rw [Measure.map_map (measurable_markedRadialAreaWindow hB) continuous_markedRadialAreaConfiguration.measurable,
    Measure.map_map ((measurable_markedRadialAreaWindow hB).comp continuous_markedRadialAreaConfiguration.measurable)
      PlanarPoissonSample.continuous_configuration.measurable]
  have he : (markedRadialAreaWindow B ∘ markedRadialAreaConfiguration) ∘ PlanarPoissonSample.configuration =
      fun x ↦ ((PlanarPoissonSample.atoms x).restrict (radialArea ⁻¹' B)).map radialDirectionCoordinates :=
    funext fun x ↦ markedRadialAreaWindow_configuration hB (PlanarPoissonSample.configuration x)
  rw [he]
  exact unitPlanarPoisson_radialDirectionWindowLaw hB hBb hPos

end NHBandPoisson

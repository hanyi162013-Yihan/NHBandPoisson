module

public import NHBandPoisson.CrossoverConeWeylChamberKernel
public import NHBandPoisson.CrossoverConeRadialHeatNormalization
public import NHBandPoisson.NormalizedDensityTotalVariationLimit
public import NHBandPoisson.MeasureTotalVariationMapProduct

/-! The normalized Weyl transition from distinct starting spectra
converges in total variation to the analytic law from the identity. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace NHBandPoisson

local notation "X[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "μ[" k "]" => Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))

theorem crossoverConeIdentityRadialHeatDensity_eq_vandermonde {k : ℕ} {T : ℝ}
    (hT : 0 < T) (y : X[k]) :
    crossoverConeIdentityRadialHeatDensity T y =
      (Real.exp (-T*ginibreWeylZeroEnergy k/2)/
        (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k)) *
      ((∏ i, gaussianPDFReal 0 T.toNNReal (y i))*(Matrix.vandermonde y).det*
        crossoverConeWeylDenominator y) := by
  have hDen : (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k)≠0 :=
    (mul_pos (ginibreWeylGaussianMass_pos k) (pow_pos hT _)).ne'
  unfold crossoverConeIdentityRadialHeatDensity crossoverConeContinuousRadialHeatKernel
    crossoverConeGaussianOrbitalFactor crossoverConeRadialHeatFactor
  simp only [Pi.zero_apply,zero_div,crossoverConeWeylRatio_zero,one_mul]
  rw [show (fun _ : Fin k ↦ (0:ℝ))=0 from rfl,ginibreOrbitalRealIntegral_zero_right]
  simp only [mul_one,gaussianPDFReal_def,Real.coe_toNNReal _ hT.le,sub_zero,
    zero_pow (by norm_num : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,Finset.prod_const_one]
  rw [crossoverConeWeylDenominator_eq_vandermonde_mul_ratio]
  field_simp [hDen,(crossoverConeWeylRatio_pos y).ne']

theorem crossoverConeIdentityRadialHeatDensity_perm {k : ℕ} {T : ℝ} (hT : 0 < T)
    (y : X[k]) (σ : Equiv.Perm (Fin k)) :
    crossoverConeIdentityRadialHeatDensity T (y ∘ σ) = crossoverConeIdentityRadialHeatDensity T y := by
  let s : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  have hs : s*s = 1 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [s,h]
  have hV : (Matrix.vandermonde (y ∘ σ)).det = s*(Matrix.vandermonde y).det :=
    Matrix.det_permute σ (Matrix.vandermonde y)
  have hW : crossoverConeWeylDenominator (y ∘ σ) = s*crossoverConeWeylDenominator y :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦ Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*y j))
  have hG : (∏ i, gaussianPDFReal 0 T.toNNReal ((y ∘ σ) i)) =
      ∏ i, gaussianPDFReal 0 T.toNNReal (y i) :=
    Equiv.prod_comp σ (fun i ↦ gaussianPDFReal 0 T.toNNReal (y i))
  rw [crossoverConeIdentityRadialHeatDensity_eq_vandermonde hT,
    crossoverConeIdentityRadialHeatDensity_eq_vandermonde hT,hV,hW,hG]
  congr 1
  calc
    _ = (s*s)*((∏ i, gaussianPDFReal 0 T.toNNReal (y i))*(Matrix.vandermonde y).det*
        crossoverConeWeylDenominator y) := by ring
    _ = _ := by rw [hs,one_mul]

set_option maxHeartbeats 2100000 in
theorem tendsto_tvDist_crossoverConeWeylRadialKernel_identity {k : ℕ} {T : ℝ}
    (hT : 0 < T) (x : ℕ → X[k]) (hx : ∀ n, StrictMono (x n)) (hx₀ : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (crossoverConeWeylRadialKernel k T (x n))
      (crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure X[k])) atTop (𝓝 0) := by
  let F (n : ℕ) (y : X[k]) := ENNReal.ofReal (crossoverConeWeylRadialDensity T (x n) y)
  let f (y : X[k]) := ENNReal.ofReal (crossoverConeIdentityRadialHeatDensity T y)
  have hF (n : ℕ) : Measurable (F n) := (measurable_crossoverConeWeylRadialDensity_right T (x n)).ennreal_ofReal
  have hf : Measurable f := (continuous_crossoverConeIdentityRadialHeatDensity T).measurable.ennreal_ofReal
  have hFM (n : ℕ) : (∫⁻ y, F n y ∂μ[k]) = 1 := by
    have h : (crossoverConeWeylRadialKernel k T (x n)) Set.univ = 1 := by
      rw [crossoverConeWeylRadialKernel_apply_univ hT,ite_eq_left (hx n).injective]
    rwa [crossoverConeWeylRadialKernel_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hfM : (∫⁻ y, f y ∂μ[k]) = 1 := by
    have h := measure_univ (μ := (crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure X[k]))
    change (μ[k].withDensity f) Set.univ = 1 at h
    rwa [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hPoint (y : X[k]) : Tendsto (fun n ↦ F n y) atTop (𝓝 (f y)) := by
    by_cases hy : Injective y
    · let σ := Tuple.sort y
      let z := y ∘ σ
      have hz : StrictMono z := (Tuple.monotone_sort y).strictMono_of_injective (hy.comp σ.injective)
      let D : ℝ := crossoverConeWeylDenominator z^2
      have hD : D ≠ 0 := pow_ne_zero _ (crossoverConeWeylDenominator_pos hz).ne'
      let G (w : X[k]) := crossoverConeContinuousRadialHeatKernel T w z * D
      have hG : Continuous G := ((continuous_crossoverConeContinuousRadialHeatKernel T).comp
        (continuous_id.prodMk continuous_const)).mul_const _
      have hEq (n : ℕ) : F n y = ENNReal.ofReal (G (x n)) := by
        unfold F G
        rw [← crossoverConeWeylRadialDensity_perm_output T (x n) y σ,
          crossoverConeContinuousRadialHeatKernel_eq_of_strictMono hT (hx n) hz,
          crossoverConeRadialHeatKernel_eq_radialDensity_div_volume]
        exact congrArg ENNReal.ofReal (div_mul_cancel₀ _ hD).symm
      have hLim : f y = ENNReal.ofReal (G 0) := by
        unfold f G
        rw [← crossoverConeIdentityRadialHeatDensity_perm hT y σ]
        rfl
      rw [hLim]
      exact ((ENNReal.continuous_ofReal.comp hG).continuousAt.tendsto.comp hx₀).congr fun n ↦ (hEq n).symm
    · have hF₀ (n : ℕ) : F n y = 0 := by
        simp only [F,crossoverConeWeylRadialDensity_zero_of_output_collision T (x n) hy,ENNReal.ofReal_zero]
      have hf₀ : f y = 0 := by
        simp only [f,crossoverConeIdentityRadialHeatDensity,crossoverConeWeylDenominator_eq_zero_of_not_injective hy,
          zero_pow (by norm_num : 2 ≠ 0),mul_zero,ENNReal.ofReal_zero]
      simp only [hF₀,hf₀,tendsto_const_nhds]
  have h := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one μ[k] F f hF hf hFM hfM (ae_of_all _ hPoint)
  exact h.congr fun n ↦ by
    rw [crossoverConeWeylRadialKernel_apply]
    rfl

def crossoverConeIdentityWeylChamberLaw {k : ℕ} {T : ℝ} (hT : 0 < T) : ProbabilityMeasure Y[k] :=
  (crossoverConeIdentityRadialHeatLaw hT).map (crossoverWeylChamberSort k)

theorem tendsto_tvDist_crossoverConeWeylChamberKernel_identity {k : ℕ} {T : ℝ}
    (hT : 0 < T) (x : ℕ → Y[k]) (hx₀ : Tendsto (fun n ↦ (x n).val) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (crossoverConeWeylChamberKernel k T (x n))
      (crossoverConeIdentityWeylChamberLaw (k := k) hT : Measure Y[k])) atTop (𝓝 0) := by
  have hLim := tendsto_tvDist_crossoverConeWeylRadialKernel_identity hT (fun n ↦ (x n).val)
    (fun n ↦ (x n).property) hx₀
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hLim
  let ν := crossoverConeWeylRadialKernel k T (x n).val
  let _ : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [crossoverConeWeylRadialKernel_apply_univ hT,ite_eq_left (x n).property.injective]⟩
  rw [crossoverConeWeylChamberKernel_apply,crossoverConeIdentityWeylChamberLaw,ProbabilityMeasure.toMeasure_map]
  exact tvDist_map_le_of_measurable ν _ (measurable_crossoverWeylChamberSort k)

end NHBandPoisson

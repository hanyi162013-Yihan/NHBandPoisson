module

public import NHBandPoisson.CriticalRingSpatialLogChordTests
public import NHBandPoisson.FixedProbabilityMeasureTestConvergence
public import NHBandPoisson.CompactRandomTestConvergence

/-! The empirical spatial distribution of mesoscopic log-mass
chords converges in probability in the weak topology. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "Y" => unitInterval × ℝ

def finEmpiricalObservationLaw {X : Type*} [MeasurableSpace X] (k : ℕ)
    (x : Fin (k+1) → X) : ProbabilityMeasure X :=
  empiricalObservationLaw (fun j ↦ x (Fin.ofNat (k+1) j)) k

theorem integral_finEmpiricalObservationLaw {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (k : ℕ) (x : Fin (k+1) → X) (H : X → ℝ) :
    (∫ y, H y ∂(finEmpiricalObservationLaw k x : Measure X)) =
      ((k+1:ℕ):ℝ)⁻¹*(∑ j, H (x j)) := by
  unfold finEmpiricalObservationLaw
  rw [integral_empiricalObservationLaw,← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : Fin.ofNat (k+1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [hj]

def ringSpatialLogChordEmpiricalLaw (k : ℕ) (W : ℝ) (b : Fin (k+1)) (x : Fin (k+1) → ℝ) :
    ProbabilityMeasure Y :=
  finEmpiricalObservationLaw k (fun j ↦ (quadraticRingSiteTime j,ringScaledLogMassChord W j b x))

theorem integral_ringSpatialLogChordEmpiricalLaw (k : ℕ) (W : ℝ)
    (b : Fin (k+1)) (x : Fin (k+1) → ℝ) (H : Y → ℝ) :
    (∫ y, H y ∂(ringSpatialLogChordEmpiricalLaw k W b x : Measure Y)) =
      ringSpatialLogChordAverage W b H x :=
  integral_finEmpiricalObservationLaw _ _ _

def spatialMesoscopicGaussianLaw : ProbabilityMeasure Y :=
  (ProbabilityMeasure.prod (⟨unitIntervalUniformReal,inferInstance⟩ : ProbabilityMeasure ℝ)
    nearOriginRingMesoscopicGaussianProbability).map (Prod.map (projIcc 0 1 zero_le_one) id)

theorem integral_spatialMesoscopicGaussianLaw {H : Y → ℝ} (hH : Continuous H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) :
    let a : C(unitInterval, ℝ) := ⟨fun t ↦ ∫ x, H (t,x) ∂(nearOriginRingMesoscopicGaussianProbability : Measure ℝ),
      continuous_integral_spatialMesoscopicGaussianTest hH hB⟩
    (∫ p, H p ∂(spatialMesoscopicGaussianLaw : Measure Y)) = unitIntervalPathMean a := by
  intro a
  let γ := (nearOriginRingMesoscopicGaussianProbability : Measure ℝ)
  let F : ℝ × ℝ → Y := Prod.map (projIcc 0 1 zero_le_one) id
  have hF : Measurable F := (continuous_projIcc.prodMap continuous_id).measurable
  have hI : Integrable (H ∘ F) (unitIntervalUniformReal.prod γ) :=
    integrable_of_measurable_abs_le (hH.measurable.comp hF) (fun _ ↦ hB _)
  change (∫ p, H p ∂(unitIntervalUniformReal.prod γ).map F) = _
  rw [integral_map hF.aemeasurable hH.measurable.aestronglyMeasurable]
  change (∫ p, (H ∘ F) p ∂unitIntervalUniformReal.prod γ) = _
  rw [integral_prod _ hI,unitIntervalPathMean_eq_integral]
  rfl

set_option maxHeartbeats 10700000 in
theorem tendsto_measureReal_ringSpatialLogChordEmpiricalLaw_dist
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hArc : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
        Measure (Fin (k n+1) → ℝ))
      P.real {x | ε < levyProkhorovDist
        (ringSpatialLogChordEmpiricalLaw (k n) ((m n+2:ℕ):ℝ) (b n) x : Measure Y)
        (spatialMesoscopicGaussianLaw : Measure Y)}) atTop (𝓝 0) := by
  let μ (n : ℕ) := ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure (Fin (k n+1) → ℝ))
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure (Fin (k n+1) → ℝ)))
  let F (n : ℕ) := ringSpatialLogChordEmpiricalLaw (k n) ((m n+2:ℕ):ℝ) (b n)
  let G := spatialMesoscopicGaussianLaw
  apply tendsto_measureReal_levyProkhorovDist_gt_of_test_convergence_to_fixed P F G _ hε
  intro H a ha
  have hB (p : Y) : |H p| ≤ ‖H‖ := by simpa only [Real.norm_eq_abs] using H.norm_coe_le_norm p
  let a₀ : C(unitInterval, ℝ) :=
    ⟨fun t ↦ ∫ x, H (t,x) ∂(nearOriginRingMesoscopicGaussianProbability : Measure ℝ),
      continuous_integral_spatialMesoscopicGaussianTest H.continuous hB⟩
  let Z (n : ℕ) (x : Fin (k n+1) → ℝ) := ringSpatialLogChordAverage ((m n+2:ℕ):ℝ) (b n) H x-unitIntervalPathMean a₀
  have hRef : (∫ y, H y ∂(G : Measure Y)) = unitIntervalPathMean a₀ :=
    integral_spatialMesoscopicGaussianLaw H.continuous hB
  have hBnd (n : ℕ) (x : Fin (k n+1) → ℝ) : |Z n x| ≤ 2*‖H‖ := by
    change |ringSpatialLogChordAverage ((m n+2:ℕ):ℝ) (b n) H x-unitIntervalPathMean a₀| ≤ _
    rw [← integral_ringSpatialLogChordEmpiricalLaw (k n),← hRef]
    exact (abs_sub _ _).trans ((add_le_add (abs_integral_le_bound_of_forall_abs_le _ hB)
      (abs_integral_le_bound_of_forall_abs_le _ hB)).trans_eq (by ring))
  have hI (n : ℕ) : Integrable (fun x ↦ (Z n x)^2) (P n) := by
    apply integrable_of_measurable_abs_le (M := (2*‖H‖)^2)
      (((measurable_ringSpatialLogChordAverage _ _ H.continuous.measurable).sub_const _).pow_const 2)
    intro x
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs (Z n x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBnd n x) 2
  have h := tendsto_integral_sq_ringWindowSpatialLogChord_sub_gaussianTest
    m k hk hWidth hA₀ hA hLower hUpper r hr hRadius U hU hSub hCount left b hb hArc hRate H.continuous hB
  have hP := tendsto_measureReal_abs_gt_of_tendsto_integral_sq P Z (Eventually.of_forall hI) h ha
  refine hP.congr fun n ↦ congrArg (P n).real ?_
  ext x
  simp only [mem_ofPred_eq,Z,hRef,integral_ringSpatialLogChordEmpiricalLaw,F]

end NHBandPoisson

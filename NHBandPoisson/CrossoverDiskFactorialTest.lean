module

public import NHBandPoisson.CrossoverCompactDensityTests
public import NHBandPoisson.BandWindowFactorialDensities
public import NHBandPoisson.PoissonWindowCountVariation
public import NHBandPoisson.FiniteConfigurationMatching

/-! The factorial intensity on an offset disk is the falling-factorial
moment of the actual finite eigenvalue count. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem integrable_scaledBandWindowCount_pow {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (a : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) (j : ℕ) :
    Integrable (fun A ↦ (scaledBandWindowCount s a B A:ℝ)^j) μ := by
  have hM := measurable_scaledBandWindowCount (W:=W) (L:=L) s a hB
  apply Integrable.of_bound (((measurable_of_countable (fun n : ℕ ↦ (n:ℝ)^j)).comp hM).aestronglyMeasurable)
    ((Fintype.card (BandEigenvalueIndex W L):ℝ)^j)
  exact .of_forall fun A ↦ by
    change ‖(scaledBandWindowCount s a B A:ℝ)^j‖≤_
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) _) _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (finitePointWindowCount_le_card _ _)) _

theorem integrable_scaledBandWindowCount_descFactorial {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (a : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) (j : ℕ) :
    Integrable (fun A ↦ ((scaledBandWindowCount s a B A).descFactorial j:ℝ)) μ :=
  (integrable_scaledBandWindowCount_pow μ s a hB j).mono'
    (((measurable_of_countable (fun m : ℕ ↦ (m.descFactorial j:ℝ))).comp
      (measurable_scaledBandWindowCount s a hB)).aestronglyMeasurable)
    (.of_forall fun A ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.descFactorial_le_pow (scaledBandWindowCount s a B A) j)

theorem bandSpectralFactorialIntensity_windowTupleSet_eq_count {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (a : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) (j : ℕ) :
    bandSpectralFactorialIntensity μ j s a (windowTupleSet B j) =
      ENNReal.ofReal (∫ A,((scaledBandWindowCount s a B A).descFactorial j:ℝ) ∂μ) := by
  classical
  let Q := windowTupleSet B j
  let g := Q.indicator (1:(Fin j→ℂ)→ℝ≥0∞)
  have hQ : MeasurableSet Q := measurableSet_windowTupleSet hB j
  have hG : Measurable g := measurable_const.indicator hQ
  rw [← setLIntegral_one,← lintegral_indicator hQ]
  change (∫⁻ z,g z ∂bandSpectralFactorialIntensity μ j s a)=_
  rw [lintegral_bandSpectralFactorialIntensity _ _ _ hG,
    ofReal_integral_eq_lintegral_ofReal (integrable_scaledBandWindowCount_descFactorial μ s a hB j)
      (.of_forall fun _ ↦ Nat.cast_nonneg _)]
  apply lintegral_congr
  intro A
  let Z (i : BandEigenvalueIndex W L) := (s:ℂ)*(orderedEigenvalues A i-a)
  have hZ (e : Fin j ↪ BandEigenvalueIndex W L) : (fun i ↦ Z (e i))∈Q ↔ ∀ i,Z (e i)∈B := by
    simp [Q,windowTupleSet]
  change (∑ e : Fin j ↪ BandEigenvalueIndex W L,g (fun i ↦ Z (e i)))=
    ENNReal.ofReal ((scaledBandWindowCount s a B A).descFactorial j:ℝ)
  have h := factorial_mul_windowSubconfigurationSum B Z j (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  have hW : (j.factorial:ℝ)*windowSubconfigurationSum (fun _ ↦ 1) j (FinitePlanarPoisson.windowState B Z) =
      ((scaledBandWindowCount s a B A).descFactorial j:ℝ) := by
    let p := FinitePlanarPoisson.windowState B Z
    let x (i : Fin p.1) := p.2 i.val
    have hCount : p.1=scaledBandWindowCount s a B A := FinitePlanarPoisson.windowState_count B Z
    change (j.factorial:ℝ)*(((List.ofFn x).sublistsLen j).map (fun _ ↦ (1:ℝ))).sum=_
    rw [← sum_embeddings_eq_factorial_mul_sublistsLen x (fun _ ↦ 1) (fun _ _ _ ↦ rfl)]
    simp [Fintype.card_embedding_eq,hCount]
  rw [hW] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  simp only [g,indicator,Pi.one_apply,hZ,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← ENNReal.ofReal_natCast,h]

theorem windowTupleSet_closedBall_eq {R : ℝ} (hR : 0≤R) (j : ℕ) :
    windowTupleSet (closedBall (0:ℂ) R) j=closedBall (0:Fin j→ℂ) R := by
  ext x
  simp [windowTupleSet,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]

end NHBandPoisson

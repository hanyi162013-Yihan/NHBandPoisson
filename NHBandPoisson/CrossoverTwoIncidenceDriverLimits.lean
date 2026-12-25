module

public import NHBandPoisson.CrossoverTwoIncidenceCorrectionLimits
public import NHBandPoisson.CrossoverOutsideShearCoordinateMoments

/-! Using the actual outside coordinate as the third factor satisfies
the independence and moment requirements of the two-incidence estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "I[" k "]" => Fin k × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

set_option maxHeartbeats 15000000 in
theorem tendsto_measure_crossoverTwoIncidenceCorrections_driverLaw
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (e : ∀ i, J[n i] → J[n i]) (f : ∀ i, Equiv.Perm J[n i]) (g : ∀ i, J[n i] → J[n i])
    (b c : I[k]) (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2)
    {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let S (i : ℕ) := crossoverFrameCurrentShearSplit (n i) k m
    let R (i : ℕ) (p : P[n i,k+1+m]) := crossoverFrameOtherFrozenDriverReadout (K i) (S i p).1
    let u (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) :=
      crossoverOutsideShearCoordinate (K i) (Real.sqrt (W i)) (g i j) a d (S i p).1
    let Δ (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (t : I[k]) :=
      crossoverCoupledShearSiteCorrection (K i) (R i p).2 (R i p).1
        (Real.sqrt (W i)) (S i p).2 j t
    let F (i : ℕ) (p : P[n i,k+1+m]) :=
      (∑ j, u i p j * Δ i p (e i j) b *
        (Real.sqrt (W i) * crossoverUnrestrictedShearComponents (S i p).2 c (f i j))) / Real.sqrt (W i)
    let G (i : ℕ) (p : P[n i,k+1+m]) :=
      (∑ j, u i p j * Δ i p (e i j) b * Δ i p (f i j) c) / Real.sqrt (W i)
    let Λ (i : ℕ) := crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1 + m)
    Tendsto (fun i ↦ Λ i {p | ε ≤ |F i p|}) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ Λ i {p | ε ≤ |G i p|}) atTop (𝓝 0) := by
  intro K S R u Δ F G Λ
  let Ω (i : ℕ) := CrossoverFrameOtherDrivers (n i) k m
  let θ (i : ℕ) := crossoverFrameOtherDriverLaw (n i) k (q i) (W i) m
  let μ (i : ℕ) := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) (K i))
  let frozen (i : ℕ) := crossoverFrameOtherFrozenDriverReadout (n := n i) (k := k) (m := m) (K i)
  let v (i : ℕ) (p : Ω i) (j : J[n i]) :=
    crossoverOutsideShearCoordinate (K i) (Real.sqrt (W i)) (g i j) a d p
  let s (i : ℕ) := Real.sqrt (W i)
  let Y (i : ℕ) (p : Ω i × Z[k,n i]) (j : J[n i]) (t : I[k]) :=
    crossoverCoupledShearSiteCorrection (K i) (frozen i p.1).2 (frozen i p.1).1 (s i) p.2 j t
  let f₁ (i : ℕ) (p : Ω i × Z[k,n i]) :=
    (∑ j, v i p.1 j * Y i p (e i j) b *
      (s i * crossoverUnrestrictedShearComponents p.2 c (f i j))) / s i
  let f₂ (i : ℕ) (p : Ω i × Z[k,n i]) :=
    (∑ j, v i p.1 j * Y i p (e i j) b * Y i p (f i j) c) / s i
  have hθ (i : ℕ) : IsProbabilityMeasure (θ i) := isProbabilityMeasure_crossoverFrameOtherDriverLaw (n i) k (q i) (W i) m
  have hK (i : ℕ) := (ginibreCyclicComplexRowCovariance_bounds (hq i) hδ (hBulk i) (hW i) (n i)).1
  have hFrozen (i : ℕ) := measurePreserving_crossoverFrameOtherFrozenDriverReadout (n i) k m (q i) (W i) (hK i)
  have hS (i : ℕ) : MeasurePreserving (S i) (Λ i) ((θ i).prod (μ i)) :=
    measurePreserving_crossoverFrameCurrentShearSplit (n i) k (q i) (W i) m
  have hv (i : ℕ) (j : J[n i]) : Measurable (fun p ↦ v i p j) :=
    measurable_crossoverOutsideShearCoordinate (K i) (s i) (g i j) a d
  obtain ⟨C, _, hC⟩ := exists_integral_sq_crossoverOutsideShearCoordinate_le hδ hδ' k m
  have hM (i : ℕ) (j : J[n i]) : MemLp (fun p ↦ v i p j) 2 (θ i) ∧
      (∫ p, (v i p j) ^ 2 ∂θ i) ≤ C :=
    hC (hn i) (hq i) (hBulk i) (hW i) (g i j) a d
  have hLimit := tendsto_measure_crossoverTwoIncidenceCorrections hδ hδ' hk n q W hq hBulk hW hWide
    (Eventually.of_forall hn) hWidth θ frozen hFrozen v hv (fun i j ↦ (hM i j).1) (fun i j ↦ (hM i j).2)
    e f b c hε
  have hY (i : ℕ) (j : J[n i]) (t : I[k]) : Measurable (fun p ↦ Y i p j t) :=
    (measurable_crossoverCoupledShearSiteCorrection (K i) (s i) j t).comp
      (((hFrozen i).measurable.comp measurable_fst).prodMk measurable_snd)
  have hf₁ (i : ℕ) : Measurable (f₁ i) := by
    apply Measurable.div_const _ _
    apply Finset.measurable_sum
    intro j _
    have hX : Measurable (fun z : Z[k,n i] ↦ s i * crossoverUnrestrictedShearComponents z c (f i j)) :=
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : J[n i] ↦ ℝ) (f i j)).continuous.measurable.comp
        ((measurable_pi_apply c).comp (continuous_crossoverUnrestrictedShearComponents k (n i)).measurable))).const_mul _
    exact (((hv i j).comp measurable_fst).mul (hY i (e i j) b)).mul (hX.comp measurable_snd)
  have hf₂ (i : ℕ) : Measurable (f₂ i) := by
    apply Measurable.div_const _ _
    apply Finset.measurable_sum
    intro j _
    exact (((hv i j).comp measurable_fst).mul (hY i (e i j) b)).mul (hY i (f i j) c)
  constructor
  · refine hLimit.1.congr' (Eventually.of_forall fun i ↦ ?_)
    exact ((hS i).measure_preimage
      (measurableSet_le measurable_const (continuous_abs.measurable.comp (hf₁ i))).nullMeasurableSet).symm
  · refine hLimit.2.congr' (Eventually.of_forall fun i ↦ ?_)
    exact ((hS i).measure_preimage
      (measurableSet_le measurable_const (continuous_abs.measurable.comp (hf₂ i))).nullMeasurableSet).symm

end NHBandPoisson

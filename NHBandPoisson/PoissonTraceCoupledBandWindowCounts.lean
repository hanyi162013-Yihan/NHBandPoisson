module

public import NHBandPoisson.PoissonTraceCoupledWindowCounts

/-! The two-view count limit applies to the original and trace-centered
eigenvalues of the same sampled matrix. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

def traceCoupledBandWindowCountVectorLaw {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) (B : I → Set ℂ) (D : J → Set ℂ) : Measure ((I → ℕ) × (J → ℕ)) :=
  μ.map (fun A ↦ (fun i ↦ scaledBandWindowCount s z (B i) A,
    fun j ↦ scaledBandWindowCount s z (D j) (traceCenteredMatrix A)))

private theorem measurableSet_integerWindowMass {B : I → Set ℂ} (hB : ∀ i, IsCompact (B i)) :
    MeasurableSet {p : PlanarVagueMeasure | ∀ i, ∃ k : ℕ, p.measure.real (B i) = (k:ℝ)} := by
  have h : {p : PlanarVagueMeasure | ∀ i, ∃ k : ℕ, p.measure.real (B i) = (k:ℝ)} =
      ⋂ i, ⋃ n : ℕ, {p | p.measure.real (B i) = (n:ℝ)} := by ext p; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun n ↦
    (PlanarVagueMeasure.measurable_compactWindowMass (hB i)) (measurableSet_singleton (n:ℝ))

set_option maxHeartbeats 3300000 in
theorem traceCoupledBandWindowCountVectorLaw_eq_map_and_ae_integer {W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) {B : I → Set ℂ} {D : J → Set ℂ}
    (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j)) :
    let Q := traceCoupledSpectralPointProcessLaw μ s z
    traceCoupledBandWindowCountVectorLaw μ s z B D =
      (Q.map (traceCoupledWindowCountReadout B D) : Measure ((I → ℕ) × (J → ℕ))) ∧
    ∀ᵐ p ∂(Q : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)),
      (∀ i, ∃ k : ℕ, p.2.1.measure.real (B i) = (k:ℝ)) ∧
      (∀ j, ∃ k : ℕ, p.2.2.measure.real (D j) = (k:ℝ)) := by
  intro Q
  let C (A : BandMatrix W L) :=
    PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
  let F (A : BandMatrix W L) := (standardizedMatrixTrace A,C A,C (traceCenteredMatrix A))
  have hC : Measurable C := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const z |>.const_mul (s:ℂ))
  have hF : Measurable F := (continuous_standardizedMatrixTrace W L).measurable.prodMk
    (hC.prodMk (hC.comp (continuous_traceCenteredMatrix W L).measurable))
  have hMF : (Q : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)) = μ.map F :=
    traceCoupledSpectralPointProcessLaw_toMeasure hW hL μ s z
  have hCount (A : BandMatrix W L) (K : Set ℂ) (hK : MeasurableSet K) :
      (C A).measure.real K = (scaledBandWindowCount s z K A:ℝ) := by
    rw [measureReal_def,measure_ofFinite_eq_windowCount _ hK,ENNReal.toReal_natCast]
    rfl
  constructor
  · rw [ProbabilityMeasure.toMeasure_map,hMF,
      Measure.map_map (measurable_traceCoupledWindowCountReadout hB hD) hF]
    unfold traceCoupledBandWindowCountVectorLaw
    congr 1
    funext A
    change _ = (fun i ↦ ⌊(C A).measure.real (B i)⌋₊,fun j ↦ ⌊(C (traceCenteredMatrix A)).measure.real (D j)⌋₊)
    simp only [hCount _ _ (hB _).measurableSet,hCount _ _ (hD _).measurableSet,Nat.floor_natCast]
  · rw [hMF]
    let E := (fun p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure ↦ p.2.1) ⁻¹'
        {p | ∀ i, ∃ k : ℕ, p.measure.real (B i) = (k:ℝ)} ∩
      (fun p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure ↦ p.2.2) ⁻¹'
        {p | ∀ j, ∃ k : ℕ, p.measure.real (D j) = (k:ℝ)}
    have hE : MeasurableSet E :=
      (measurable_snd.fst (measurableSet_integerWindowMass hB)).inter
        (measurable_snd.snd (measurableSet_integerWindowMass hD))
    change ∀ᵐ p ∂μ.map F, p ∈ E
    apply (ae_map_iff hF.aemeasurable hE).mpr
    exact ae_of_all _ fun A ↦
      ⟨fun i ↦ ⟨_,hCount A (B i) (hB i).measurableSet⟩,
      fun j ↦ ⟨_,hCount (traceCenteredMatrix A) (D j) (hD j).measurableSet⟩⟩

theorem tendstoUniformly_traceCoupledBandWindowCountVectorLaw
    {W L : ℕ → ℕ} (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 < L n)
    (μ : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ℕ → ℝ) (z : ℕ → ℂ) {r : ℝ}
    (h : Tendsto (fun n ↦ traceCoupledSpectralPointProcessLaw (μ n) (s n) (z n)) atTop
      (𝓝 (poissonTraceCoupledLimitLaw r)))
    {B : I → Set ℂ} {D : J → Set ℂ} (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j))
    (hBN : ∀ i, volume (frontier (B i)) = 0) (hDN : ∀ j, volume (frontier (D j)) = 0) :
    TendstoUniformly (fun n S ↦ (traceCoupledBandWindowCountVectorLaw (μ n) (s n) (z n) B D).real S)
      (fun S ↦ ((poissonTraceCoupledLimitLaw r).map (traceCoupledWindowCountReadout B D) :
        Measure ((I → ℕ) × (J → ℕ))).real S) atTop := by
  have hCount (n : ℕ) := traceCoupledBandWindowCountVectorLaw_eq_map_and_ae_integer
    (hW n) (hL n) (μ n) (s n) (z n) hB hD
  simp_rw [fun n ↦ (hCount n).1]
  exact tendstoUniformly_traceCoupledWindowCountLaw _ r h hB hD hBN hDN (fun n ↦ (hCount n).2)

end NHBandPoisson


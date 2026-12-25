module

public import NHBandPoisson.WeakObservationLawStability
public import NHBandPoisson.IndependentBandEmpiricalPoisson
public import NHBandPoisson.CountableSeparatedRingOpenAlmostSureSpectra

/-! Independent periodic matrices and their ordinary cuts have an
almost-sure joint empirical limit with the same Poisson configuration
for the two spectra at each center. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

def jointOneCutPoissonLaw (C : Type*) : ProbabilityMeasure (Bool → C → PlanarVagueMeasure) :=
  (countableUnitPlanarPoissonLaw C).map (fun p (_ : Bool) ↦ p)

theorem jointOneCutPoissonLaw_innerRegular (C : Type*) [Countable C] :
    (jointOneCutPoissonLaw C : Measure (Bool → C → PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen :=
  innerRegular_probabilityMeasure_map_continuous (countableUnitPlanarPoissonLaw C)
    (continuous_pi fun _ ↦ continuous_id) (countableUnitPlanarPoissonLaw_innerRegular C)

def jointOneCutBandConfiguration {W L : ℕ} {C : Type*} (s : C → ℝ) (z : C → ℂ)
    (A : BandMatrix W L) (b : Bool) : C → PlanarVagueMeasure :=
  jointScaledBandConfiguration s z (cutPairView A b)

theorem measurable_jointOneCutBandConfiguration {W L : ℕ} {C : Type*} (s : C → ℝ) (z : C → ℂ) :
    Measurable (jointOneCutBandConfiguration (W:=W) (L:=L) s z) :=
  Measurable.of_eval fun b ↦ (measurable_jointScaledBandConfiguration s z).comp (measurable_cutPairView W L b)

universe u

def BulkCountableSeparatedIndependentOneCutEmpiricalSpectra : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C],∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n,0≤R n) → (∀ n c,‖a n c‖≤R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
        (∀ c c',c≠c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
          let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let v (n : ℕ) (c : C) := z n+a n c/(s n:ℂ)
          ∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
            Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦
              jointOneCutBandConfiguration (fun _ : C ↦ s k) (v k) (A k)) n) atTop
              (𝓝 (jointOneCutPoissonLaw C)) ∧
            Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ jointOneCutBandConfiguration
              (fun c ↦ Real.sqrt (((W k*L k:ℕ):ℝ)*bulkMeanDensityLimit (W k) (v k c))) (v k) (A k)) n)
              atTop (𝓝 (jointOneCutPoissonLaw C))

set_option maxHeartbeats 1900000 in
theorem bulkCountableSeparatedIndependentOneCutEmpiricalSpectra_of_coupling
    (hCouple : BulkCountableSeparatedRingOpenAlmostSureSpectra.{u}) :
    BulkCountableSeparatedIndependentOneCutEmpiricalSpectra.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz s v
  obtain ⟨P,hTarget,hMatrix,_,_,hAE⟩ :=
    hCouple δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz
  let Ω := ((C → PlanarPoissonSample.State) × ℝ) × ((n : ℕ) → BandMatrix (W n) (L n))
  have hEval n : Measurable (fun p : Ω ↦ p.2 n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hEval 0).aemeasurable).mp (hMatrix 0 ▸ inferInstance)
  let source (p : Ω) : C → PlanarPoissonSample.State := p.1.1
  have hSource : Measurable source := measurable_fst.comp measurable_fst
  let cfg (q : C → PlanarPoissonSample.State) (c : C) := PlanarPoissonSample.configuration (q c)
  have hCfg : Measurable cfg := Measurable.of_eval fun c ↦
    PlanarPoissonSample.continuous_configuration.measurable.comp (measurable_pi_apply c)
  let dup (q : C → PlanarVagueMeasure) (_ : Bool) := q
  have hDup : Measurable dup := Measurable.of_eval fun _ ↦ measurable_id
  let Z (p : Ω) := dup (cfg (source p))
  have hZ : Measurable Z := hDup.comp (hCfg.comp hSource)
  have hPoissonLaw : observationLaw P hZ=jointOneCutPoissonLaw C := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map ((dup ∘ cfg) ∘ source) =
      ((countableUnitPlanarPoissonLaw C : Measure (C → PlanarVagueMeasure)).map dup)
    rw [← Measure.map_map (hDup.comp hCfg) hSource,hTarget,← Measure.map_map hDup hCfg]
    congr 1
    unfold independentPlanarPoissonSampleLaw cfg countableUnitPlanarPoissonLaw
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ PlanarPoissonSample.continuous_configuration.measurable)]
    rfl
  have hApply (r : ℕ → C → ℝ)
      (h : ∀ᵐ p ∂P,∀ b : Bool,Tendsto (fun n ↦ jointScaledBandConfiguration (r n) (v n)
        (cutPairView (p.2 n) b)) atTop (𝓝 (fun c ↦ PlanarPoissonSample.configuration (p.1.1 c)))) :
      ∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
        Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦ jointOneCutBandConfiguration (r k) (v k) (A k)) n)
          atTop (𝓝 (jointOneCutPoissonLaw C)) := by
    let F n := jointOneCutBandConfiguration (W:=W n) (L:=L n) (r n) (v n)
    have hF n : Measurable (F n) := measurable_jointOneCutBandConfiguration _ _
    let Y (n : ℕ) (p : Ω) := F n (p.2 n)
    have hY n : Measurable (Y n) := (hF n).comp (hEval n)
    have hAE' : ∀ᵐ p ∂P,Tendsto (fun n ↦ Y n p) atTop (𝓝 (Z p)) :=
      h.mono fun p hp ↦ tendsto_pi_nhds.mpr hp
    have hWeak := tendsto_observationLaw_of_ae_tendsto P hY hZ hAE'
    have hMarg n : observationLaw P (hY n)=observationLaw (matrixLaw (W n) (L n)) (hF n) := by
      apply ProbabilityMeasure.toMeasure_injective
      change P.map (F n ∘ (fun p ↦ p.2 n))=(matrixLaw (W n) (L n)).map (F n)
      rw [← Measure.map_map (hF n) (hEval n),hMatrix n]
    simp_rw [hMarg,hPoissonLaw] at hWeak
    exact ae_tendsto_empirical_of_independentBandMatrixLaw matrixLaw W L F hF hWeak
      (jointOneCutPoissonLaw_innerRegular C)
  filter_upwards [hApply (fun n _ ↦ s n) (hAE.mono fun p hp b ↦ (hp b).1),
    hApply _ (hAE.mono fun p hp b ↦ (hp b).2)] with p h₁ h₂
  exact ⟨h₁,h₂⟩

end NHBandPoisson

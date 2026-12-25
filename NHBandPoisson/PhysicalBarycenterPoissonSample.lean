module

public import NHBandPoisson.PhysicalBarycenterPoissonLimit
public import NHBandPoisson.PoissonIIDSample
public import NHBandPoisson.FinitePlanarPoissonLaw

/-! The continuum exponent is the Laplace exponent of a Poisson number
of uniform planar points and independent uniform block locations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

def uniformBlockLocationLaw : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure uniformBlockLocationLaw := by
  constructor
  rw [uniformBlockLocationLaw,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one]

def boundedWindowBarycenterPositionLaw (B : Set ℂ) (hB : Bornology.IsBounded B) :
    ProbabilityMeasure (ℂ×ℝ) :=
  let σ := (volume : Measure ℂ).restrict B
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hB).ne
  ⟨(FinitePlanarPoisson.positions σ).prod uniformBlockLocationLaw,inferInstance⟩

def boundedWindowBarycenterPoissonSampleLaw (B : Set ℂ) (hB : Bornology.IsBounded B) :
    ProbabilityMeasure (PoissonIIDSample (ℂ×ℝ)) :=
  ⟨poissonIIDLaw (FinitePlanarPoisson.rate ((volume : Measure ℂ).restrict B))
      (boundedWindowBarycenterPositionLaw B hB : Measure (ℂ×ℝ)),
    inferInstance⟩

theorem integral_boundedWindowBarycenterPoissonSampleLaw
    {B : Set ℂ} (hB : Bornology.IsBounded B)
    (fR fL : C(ℂ×ℝ,ℝ)) (hR : 0≤fR) (hL : 0≤fL) :
    (∫ p,poissonIIDLaplace (fun q ↦ fR q+fL q) p ∂boundedWindowBarycenterPoissonSampleLaw B hB)=
      Real.exp (-physicalBarycenterPoissonExponent B fR fL) := by
  let σ := (volume : Measure ℂ).restrict B
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hB).ne
  let ν := FinitePlanarPoisson.positions σ
  let τ := uniformBlockLocationLaw
  let K := physicalBarycenterPoissonKernel fR fL
  change (∫ p,poissonIIDLaplace (fun q ↦ fR q+fL q) p ∂poissonIIDLaw (FinitePlanarPoisson.rate σ) (ν.prod τ))=_
  have hMeas : Measurable (fun q : ℂ×ℝ ↦ fR q+fL q) := (fR.continuous.add fL.continuous).measurable
  rw [integral_poissonIIDLaplace (FinitePlanarPoisson.rate σ) (ν.prod τ)
    hMeas (fun p ↦ add_nonneg (hR p) (hL p))]
  have hInt : Integrable K (ν.prod τ) := by
    refine Integrable.of_bound (continuous_physicalBarycenterPoissonKernel fR fL).aestronglyMeasurable 1 ?_
    apply ae_of_all
    intro p
    have h := physicalBarycenterPoissonKernel_mem_unitInterval hR hL p
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  change Real.exp (-((FinitePlanarPoisson.rate σ:ℝ)*(∫ p,K p ∂ν.prod τ)))=
    Real.exp (-(∫ w,∫ t,K (w,t) ∂τ ∂σ))
  rw [integral_prod _ hInt]
  congr 2
  exact FinitePlanarPoisson.mass_mul_integral_positions σ (fun w ↦ ∫ t,K (w,t) ∂τ)

/-- The limiting expectation is over a shared independently sampled uniform
location for each Poisson spectral point. -/
def BulkPeriodicBarycenterPoissonSampleLaplaceLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hB : Bornology.IsBounded B,
        ∀ fR fL : C(ℂ×ℝ,ℝ),0≤fR → 0≤fL →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ ∫ A,periodicBarycenterLaplace (s n) (z n) B fR fL A ∂matrixLaw (W n) (L n))
            atTop (𝓝 (∫ p,poissonIIDLaplace (fun q ↦ fR q+fL q) p ∂boundedWindowBarycenterPoissonSampleLaw B hB))

theorem bulkPeriodicBarycenterPoissonSampleLaplaceLimit_of_exponent
    (h : BulkPeriodicBarycenterPoissonLaplaceLimit) : BulkPeriodicBarycenterPoissonSampleLaplaceLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb fR fL hfR hfL s
  rw [integral_boundedWindowBarycenterPoissonSampleLaw hBb fR fL hfR hfL]
  exact h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb fR fL hfR hfL

end NHBandPoisson

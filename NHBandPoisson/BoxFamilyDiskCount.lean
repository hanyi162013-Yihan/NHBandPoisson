module

public import NHBandPoisson.DiskCountTraceComparison
public import NHBandPoisson.BoxResolventMoments

/-! An augmented configuration can be represented by a finite family
of boxes. The expected difference of its counts is bounded by a
comparison of the corresponding sums of resolvent traces. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω] {W ℓ : ℕ}

noncomputable def boxFamilyEigenvalueCount (sizes : I → ℕ)
    (A : ∀ i, BandMatrix W (sizes i)) (S : Set ℂ) : ℕ :=
  ∑ i, eigenvalueCountIn (A i) S

noncomputable def boxFamilyResolventTrace (sizes : I → ℕ)
    (A : ∀ i, BandMatrix W (sizes i)) (z : ℂ) : ℂ :=
  ∑ i, ((shiftedBandMatrix (A i) z)⁻¹).trace

theorem measurable_shiftedBandMatrix_inverse_trace_joint :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ (shiftedBandMatrix p.1 p.2)⁻¹.trace) := by
  let T (p : BandMatrix W ℓ × ℂ) := (shiftedBandMatrix p.1 p.2)⁻¹
  have hShift : Continuous (fun p : BandMatrix W ℓ × ℂ ↦ shiftedBandMatrix p.1 p.2) :=
    continuous_fst.sub (continuous_snd.smul continuous_const)
  have hT : Measurable T := measurable_complexMatrixInverse.comp hShift.measurable
  simp only [Matrix.trace,Matrix.diag]
  exact Finset.measurable_fun_sum _ fun i _ ↦ hT.eval_matrix (i := i) (j := i)

theorem measurable_boxFamilyResolventTrace_joint (sizes : I → ℕ)
    (A : ∀ i, Ω → BandMatrix W (sizes i)) (hA : ∀ i, Measurable (A i)) :
    Measurable (fun p : Ω × ℂ ↦ boxFamilyResolventTrace sizes (fun i ↦ A i p.1) p.2) := by
  unfold boxFamilyResolventTrace
  have h (i : I) : Measurable (fun p : Ω × ℂ ↦ (shiftedBandMatrix (A i p.1) p.2)⁻¹.trace) := by
    let T (p : Ω × ℂ) : BandMatrix W (sizes i) × ℂ := (A i p.1,p.2)
    let G (p : BandMatrix W (sizes i) × ℂ) := (shiftedBandMatrix p.1 p.2)⁻¹.trace
    have hT : Measurable T := ((hA i).comp measurable_fst).prodMk measurable_snd
    have hG : Measurable G := measurable_shiftedBandMatrix_inverse_trace_joint
    change Measurable (G ∘ T)
    exact hG.comp hT
  exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ h i

theorem continuousOn_sphere_boxFamilyResolventTrace (sizes : I → ℕ)
    (A : ∀ i, BandMatrix W (sizes i)) (c : ℂ) (R : ℝ)
    (h : ∀ i j, orderedEigenvalues (A i) j∉sphere c R) :
    ContinuousOn (boxFamilyResolventTrace sizes A) (sphere c R) :=
  continuousOn_finsetSum _ fun i _ ↦ continuousOn_sphere_shiftedBandMatrix_inverse_trace (A i) c R (h i)

theorem circleIntegral_boxFamilyResolventTrace_eq_diskCount
    (sizes : I → ℕ) (A : ∀ i, BandMatrix W (sizes i)) (c : ℂ) {R : ℝ} (hR : 0≤R)
    (h : ∀ i j, orderedEigenvalues (A i) j∉sphere c R) :
    circleIntegral (boxFamilyResolventTrace sizes A) c R =
      -(2*(Real.pi:ℂ)*Complex.I)*(boxFamilyEigenvalueCount sizes A (ball c R):ℂ) := by
  unfold boxFamilyResolventTrace boxFamilyEigenvalueCount
  rw [circleIntegral.integral_fun_sum
    (fun i _ ↦ circleIntegrable_shiftedBandMatrix_inverse_trace (A i) c hR (h i))]
  simp_rw [circleIntegral_shiftedBandMatrix_inverse_trace_eq_diskCount _ c hR (h _)]
  rw [← Finset.mul_sum,Nat.cast_sum]

theorem lintegral_abs_boxFamilyDiskCount_sub_le_of_trace
    (μ : Measure Ω) [SFinite μ] (sizes : I → ℕ) (sizes' : J → ℕ)
    (A : ∀ i, Ω → BandMatrix W (sizes i)) (B : ∀ j, Ω → BandMatrix W (sizes' j))
    (hA : ∀ i, Measurable (A i)) (hB : ∀ j, Measurable (B j))
    (c : ℂ) {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (hNoA : ∀ᵐ ω ∂μ, ∀ i j, orderedEigenvalues (A i ω) j∉sphere c R)
    (hNoB : ∀ᵐ ω ∂μ, ∀ i j, orderedEigenvalues (B i ω) j∉sphere c R)
    (hTrace : ∀ z∈sphere c R,
      (∫⁻ ω, ENNReal.ofReal ‖boxFamilyResolventTrace sizes (fun i ↦ A i ω) z-
        boxFamilyResolventTrace sizes' (fun j ↦ B j ω) z‖ ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal
      |(boxFamilyEigenvalueCount sizes (fun i ↦ A i ω) (ball c R):ℝ)-
        (boxFamilyEigenvalueCount sizes' (fun j ↦ B j ω) (ball c R):ℝ)| ∂μ)≤
      ENNReal.ofReal (R*C) := by
  let F (p : Ω × ℂ) := boxFamilyResolventTrace sizes (fun i ↦ A i p.1) p.2
  let G (p : Ω × ℂ) := boxFamilyResolventTrace sizes' (fun j ↦ B j p.1) p.2
  let a (ω : Ω) := (boxFamilyEigenvalueCount sizes (fun i ↦ A i ω) (ball c R):ℝ)
  let b (ω : Ω) := (boxFamilyEigenvalueCount sizes' (fun j ↦ B j ω) (ball c R):ℝ)
  let D (p : Ω × ℂ) := F p-G p
  have hD : Measurable D := (measurable_boxFamilyResolventTrace_joint sizes A hA).sub
    (measurable_boxFamilyResolventTrace_joint sizes' B hB)
  apply lintegral_ofReal_abs_le_of_circleIntegral_eq μ D hD (fun ω ↦ a ω-b ω) c hR hC _ hTrace
  filter_upwards [hNoA,hNoB] with ω h₁ h₂
  have hF : CircleIntegrable (fun z ↦ F (ω,z)) c R :=
    (continuousOn_sphere_boxFamilyResolventTrace sizes (fun i ↦ A i ω) c R h₁).circleIntegrable hR
  have hG : CircleIntegrable (fun z ↦ G (ω,z)) c R :=
    (continuousOn_sphere_boxFamilyResolventTrace sizes' (fun j ↦ B j ω) c R h₂).circleIntegrable hR
  refine ⟨hF.sub hG,?_⟩
  change circleIntegral (fun z ↦ F (ω,z)-G (ω,z)) c R=_
  rw [circleIntegral.integral_sub hF hG]
  unfold F G a b
  rw [circleIntegral_boxFamilyResolventTrace_eq_diskCount _ _ _ hR h₁,
    circleIntegral_boxFamilyResolventTrace_eq_diskCount _ _ _ hR h₂,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast,mul_sub]

/-- A planar region whose count is controlled by the trace on its boundary.
The factor is the contour length divided by (2pi). -/
structure SpectralCountRegion where
  interior : Set ℂ
  boundary : Set ℂ
  factor : ℝ
  factor_nonneg : 0≤factor
  measurable_interior : MeasurableSet interior
  measurable_boundary : MeasurableSet boundary
  volume_boundary : (volume : Measure ℂ) boundary=0
  trace_bound : ∀ {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {W : ℕ} (μ : Measure Ω) [SFinite μ] (sizes : I → ℕ) (sizes' : J → ℕ)
    (A : ∀ i, Ω → BandMatrix W (sizes i)) (B : ∀ j, Ω → BandMatrix W (sizes' j)),
    (∀ i, Measurable (A i)) → (∀ j, Measurable (B j)) →
    ∀ {C : ℝ}, 0≤C →
    (∀ᵐ ω ∂μ, ∀ i j, orderedEigenvalues (A i ω) j∉boundary) →
    (∀ᵐ ω ∂μ, ∀ i j, orderedEigenvalues (B i ω) j∉boundary) →
    (∀ z∈boundary,
      (∫⁻ ω, ENNReal.ofReal ‖boxFamilyResolventTrace sizes (fun i ↦ A i ω) z-
        boxFamilyResolventTrace sizes' (fun j ↦ B j ω) z‖ ∂μ)≤ENNReal.ofReal C) →
    (∫⁻ ω, ENNReal.ofReal
      |(boxFamilyEigenvalueCount sizes (fun i ↦ A i ω) interior:ℝ)-
        (boxFamilyEigenvalueCount sizes' (fun j ↦ B j ω) interior:ℝ)| ∂μ)≤ENNReal.ofReal (factor*C)

noncomputable def SpectralCountRegion.disk (z : ℂ) (R : ℝ) (hR : 0≤R) : SpectralCountRegion where
  interior := ball z R
  boundary := sphere z R
  factor := R
  factor_nonneg := hR
  measurable_interior := measurableSet_ball
  measurable_boundary := isClosed_sphere.measurableSet
  volume_boundary := Measure.addHaar_sphere _ z R
  trace_bound := by
    intro I J Ω hI hJ hΩ W μ hFinite sizes sizes' A B hA hB C hC
    exact lintegral_abs_boxFamilyDiskCount_sub_le_of_trace μ sizes sizes' A B hA hB z hR hC

end NHBandPoisson

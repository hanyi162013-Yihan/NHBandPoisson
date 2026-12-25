module

public import NHBandPoisson.PoissonDensityDiskCounts
public import NHBandPoisson.ScaledSpectralDiskCount
public import NHBandPoisson.LengthControlledPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Bound the expected number of points in an unfolded disk by summing
the ordinary-path mean density bounds. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem integral_openUnfoldedDiskCount_le_density {W ℓ : ℕ} (hW : 0<W) (hℓ : 0<ℓ)
    {s C : ℝ} (hs : 0<s) (hC : 0≤C) (z u : ℂ) {r : ℝ} (hr : 0≤r)
    (hD : ∀ w∈ball (z+u/(s:ℂ)) (r/s), finiteOpenDensity W ℓ w≤ENNReal.ofReal C) :
    (∫ A : BandMatrix W ℓ,
      configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) u r ∂openMatrixLaw W ℓ) ≤
    ((W*ℓ:ℕ):ℝ)*C*(Real.pi*(r/s)^2) := by
  let μ := openMatrixLaw W ℓ
  let X (A : BandMatrix W ℓ) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let F (A : BandMatrix W ℓ) := configurationDiskCount (X A) u r
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hf : Integrable F μ := integrable_configurationDiskCount μ hX u r
  have hf₀ : 0≤ᵐ[μ] F := Filter.Eventually.of_forall fun A ↦ configurationDiskCount_nonneg (X A) u r
  have HBound := expectedOpenDiskCount_le_of_pointwise_density hW hℓ (z+u/(s:ℂ)) (r/s) _ hD
  have he (A : BandMatrix W ℓ) :
      (eigenvalueCountIn A (ball (z+u/(s:ℂ)) (r/s)):ℝ) = F A :=
    (configurationDiskCount_unfolded_eq_eigenvalueCountIn A hs z u r).symm
  unfold expectedOpenDiskCount at HBound
  simp_rw [he] at HBound
  rw [← ofReal_integral_eq_lintegral_ofReal hf hf₀] at HBound
  have hMass : volume (ball (z+u/(s:ℂ)) (r/s)) = ENNReal.ofReal (Real.pi*(r/s)^2) := by
    rw [Complex.volume_ball,mul_comm,ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.ofReal_pow (by positivity),
      ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  rw [hMass, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at HBound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp HBound

namespace OpenPathPartition

variable {W ℓ : ℕ}

theorem integral_unfoldedRingLeafDiskCount_le_density (P : OpenPathPartition ℓ) (hP : P.minimumLength 1)
    (hW : 0<W) {s C : ℝ} (hs : 0<s) (hC : 0≤C) (z u : ℂ) {r : ℝ} (hr : 0≤r)
    (hD : ∀ l : P.Leaf, ∀ w∈ball (z+u/(s:ℂ)) (r/s),
      finiteOpenDensity W (P.leafLength l) w≤ENNReal.ofReal C) :
    (∫ A : BandMatrix W ℓ, configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) u r
        ∂matrixLaw W ℓ) ≤
      ((W*ℓ:ℕ):ℝ)*C*(Real.pi*(r/s)^2) := by
  let μ := matrixLaw W ℓ
  let G (l : P.Leaf) (A : BandMatrix W (P.leafLength l)) :=
    configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) u r
  let T (l : P.Leaf) (A : BandMatrix W ℓ) := P.leafMatrix (cutPeriodicWrap A) l
  have hT (l : P.Leaf) : MeasurePreserving (T l) μ (openMatrixLaw W (P.leafLength l)) :=
    (measurePreserving_eval (μ := fun i ↦ openMatrixLaw W (P.leafLength i)) l).comp
      (P.measurePreserving_ringLeafMatrix W)
  have hS (l : P.Leaf) : Integrable (fun A ↦ G l (T l A)) μ := by
    have hm : Measurable (fun A ↦
        fun j ↦ (s:ℂ)*(orderedEigenvalues (T l A) j-z)) :=
      (measurable_unfoldedRingEigenvalues s z).comp (hT l).measurable
    exact integrable_configurationDiskCount μ hm u r
  have hG (l : P.Leaf) : Measurable (G l) :=
    measurable_configurationDiskCount _ (measurable_unfoldedRingEigenvalues s z) u r
  have he (A : BandMatrix W ℓ) :
      configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) u r =
        ∑ l, G l (T l A) := by
    rw [configurationDiskCount, Fintype.sum_sigma]
    rfl
  have hE (l : P.Leaf) : (∫ A, G l (T l A) ∂μ) =
      ∫ A, G l A ∂openMatrixLaw W (P.leafLength l) := by
    rw [← (hT l).map_eq, integral_map (hT l).measurable.aemeasurable (hG l).aestronglyMeasurable]
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ ↦ hS l)]
  change (∑ l, ∫ A, G l (T l A) ∂μ) ≤ _
  simp_rw [hE]
  calc
    _ ≤ ∑ l : P.Leaf, ((W*(P.leafLength l):ℕ):ℝ)*C*(Real.pi*(r/s)^2) := by
      apply Finset.sum_le_sum
      intro l _
      have hl := P.leafLength_ge_of_minimumLength hP l
      exact integral_openUnfoldedDiskCount_le_density hW (Nat.succ_le_iff.mp hl) hs hC z u hr (hD l)
    _ = _ := by
      push_cast
      rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum,P.sum_leafLength]

end OpenPathPartition

end NHBandPoisson

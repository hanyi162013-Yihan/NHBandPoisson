module

public import NHBandPoisson.FlatRingVarianceProfile
public import NHBandPoisson.FixedWidthBulkDensity
public import GaussianDiffusePotential

/-! Apply diffuse Gaussian circular convergence to the specific ring
ensembles used as references in the density comparison. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory PeriodicBands EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal NNReal Topology

namespace NHBandPoisson

def referenceRingWidth (n : ℕ) : ℕ := n+3

def referenceRingBlocks (n : ℕ) : ℕ := referenceRingWidth n^2

theorem tendsto_referenceRingWidth : Tendsto referenceRingWidth atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by change n≤n+3; omega) tendsto_id

theorem referenceRingWidth_pos (n : ℕ) : 0<referenceRingWidth n := by
  unfold referenceRingWidth
  omega

theorem three_le_referenceRingBlocks (n : ℕ) : 3≤referenceRingBlocks n := by
  unfold referenceRingBlocks referenceRingWidth
  exact (by decide : 3≤3^2).trans (Nat.pow_le_pow_left (by omega) _)

def unitCircularGaussianLaw : CenteredUnitLaw where
  law := circularGaussian (1/2)
  probability := inferInstance
  memLp := memLp_two_id_circularGaussian _
  centered := integral_id_circularGaussian _
  variance := by
    rw [integral_norm_sq_circularGaussian]
    norm_num

instance : IsGaussian unitCircularGaussianLaw.law := isGaussian_circularGaussian _

def ringGaussianVarianceProfile (W L : ℕ → ℕ)
    (hW : ∀ n, 0<W n) (hL : ∀ n, 3≤L n) (hWidth : Tendsto W atTop atTop) :
    IndependentProfileSequence where
  size n := W n*L n
  positive n := Nat.mul_pos (hW n) (zero_lt_three.trans_le (hL n))
  S n := flatRingVarianceProfile (W n) (L n)
  nonneg _ := flatRingVarianceProfile_nonneg
  row_sum n := sum_flatRingVarianceProfile_row (hW n) (hL n)
  col_sum n := sum_flatRingVarianceProfile_col (hW n) (hL n)
  epsilon n := (3*(W n:ℝ))⁻¹
  epsilon_nonneg _ := by positivity
  entry_le _ := flatRingVarianceProfile_le
  vanishing := by
    have h : Tendsto (fun n ↦ (3:ℝ)*(W n:ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hWidth).const_mul_atTop (by norm_num)
    exact tendsto_inv_atTop_zero.comp h

theorem complexVarianceProfileMatrix_ringGaussian_eq
    (W L : ℕ → ℕ) (hW : ∀ n, 0<W n) (hL : ∀ n, 3≤L n) (hWidth : Tendsto W atTop atTop)
    (n : ℕ) (x : Fin (W n*L n) × Fin (W n*L n) → ℂ) :
    complexVarianceProfileMatrix ((ringGaussianVarianceProfile W L hW hL hWidth).S n) 0 x=
      flatRingSample (W n) (L n) x := by
  apply Matrix.ext
  intro i j
  simp [complexVarianceProfileMatrix,flatRingSample,ringGaussianVarianceProfile]

set_option maxHeartbeats 1200000 in
theorem tendsto_ringGaussian_flat_mean_spectral_distance
    (W L : ℕ → ℕ) (hW : ∀ n, 0<W n) (hL : ∀ n, 3≤L n) (hWidth : Tendsto W atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∫ x, boundedLipschitzDist
      (empiricalEigenvalueMeasure (flatRingSample (W n) (L n) x))
        (diskProbabilityMeasure 1)
      ∂Measure.pi (fun _ : Fin (W n*L n) × Fin (W n*L n) ↦ circularGaussian (1/2))) atTop (𝓝 0) := by
  let P := ringGaussianVarianceProfile W L hW hL hWidth
  let G := unitCircularGaussianLaw
  have hDim (n : ℕ) : W n≤2*P.size n := by
    have hL₀ : 0<L n := zero_lt_three.trans_le (hL n)
    exact (Nat.le_mul_of_pos_right _ hL₀).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hEntry (n : ℕ) (i j : Fin (P.size n)) : P.S n i j≤(1:ℝ)/W n := by
    refine (P.entry_le n i j).trans ?_
    change (3*(W n:ℝ))⁻¹≤(1:ℝ)/W n
    have hp : 0<(W n:ℝ) := Nat.cast_pos.mpr (hW n)
    rw [← one_div]
    exact one_div_le_one_div_of_le hp (by linarith)
  have hDiag (n : ℕ) (i : Fin (P.size n)) : 0<P.S n i i :=
    flatRingVarianceProfile_diag_pos (hW n) i
  have hLoc := gaussian_diffuse_profile_local_circular_potential P G W
    hWidth hDim (by norm_num : (0:ℝ)≤1) hEntry hDiag
  have hBL := complex_mean_spectral_distance_of_local_potentials P (fun _ _ ↦ G) hLoc
  refine hBL.congr' (Eventually.of_forall fun n ↦ ?_)
  change (∫ x, boundedLipschitzDist
      (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
      (diskProbabilityMeasure 1) ∂complexFlatEntryMeasure (fun _ ↦ unitCircularGaussianLaw))=_
  simp_rw [show ∀ x, complexVarianceProfileMatrix (P.S n) 0 x=flatRingSample (W n) (L n) x
    from complexVarianceProfileMatrix_ringGaussian_eq W L hW hL hWidth n]
  rfl

def referenceRingProfile : IndependentProfileSequence :=
  ringGaussianVarianceProfile referenceRingWidth referenceRingBlocks referenceRingWidth_pos
    three_le_referenceRingBlocks tendsto_referenceRingWidth

theorem complexVarianceProfileMatrix_referenceRing_eq (n : ℕ)
    (x : Fin (referenceRingProfile.size n) × Fin (referenceRingProfile.size n) → ℂ) :
    complexVarianceProfileMatrix (referenceRingProfile.S n) 0 x=
      flatRingSample (referenceRingWidth n) (referenceRingBlocks n) x :=
  complexVarianceProfileMatrix_ringGaussian_eq _ _ referenceRingWidth_pos
    three_le_referenceRingBlocks tendsto_referenceRingWidth n x

theorem tendsto_referenceRing_flat_mean_spectral_distance :
    Tendsto (fun n : ℕ ↦ ∫ x, boundedLipschitzDist
      (empiricalEigenvalueMeasure (flatRingSample (referenceRingWidth n) (referenceRingBlocks n) x))
        (diskProbabilityMeasure 1)
      ∂Measure.pi (fun _ : Fin (referenceRingProfile.size n) × Fin (referenceRingProfile.size n) ↦
        circularGaussian (1/2))) atTop (𝓝 0) :=
  tendsto_ringGaussian_flat_mean_spectral_distance _ _ referenceRingWidth_pos
    three_le_referenceRingBlocks tendsto_referenceRingWidth

end NHBandPoisson

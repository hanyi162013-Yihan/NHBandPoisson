module

public import NHBandPoisson.PoissonDirectionEnergy
public import NHBandPoisson.GaussianUnitary
public import NHBandPoisson.RingVarianceProfile
public import NHBandPoisson.EntryMarginals

/-! The supported entries in the selected rows form a rectangular array of
independent Gaussians. Projection to an orthonormal basis followed by the
factor square root of 3W gives a standard complex Gaussian array. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


open scoped NNReal

abbrev directionEntries (W : ℕ) (K I : Type*) [Fintype K] [Fintype I] :=
  Measure.pi (fun _ : K ↦ Measure.pi (fun _ : I ↦ entryLaw W))

theorem directionEntries_restrict {E K I : Type*} [Fintype E] [Fintype K] [Fintype I]
    (e : K × I ↪ E) :
    MeasurePreserving (fun x : E → ℂ ↦ fun j t ↦ x (e (j,t)))
      (Measure.pi (fun _ : E ↦ entryLaw W)) (directionEntries W K I) :=
  (measurePreserving_entryGroups (Equiv.sigmaEquivProd K I).symm (entryLaw W)).comp
    (measurePreserving_pi_restrict_embedding e (entryLaw W))

theorem directionScale_entry (hW : 0 < W) :
    MeasurePreserving (fun z : ℂ ↦ directionScale W * z) (entryLaw W)
      (circularGaussian (1/2)) := by
  refine ⟨measurable_const.mul measurable_id,?_⟩
  rw [entryLaw_eq_circularGaussian,directionScale,circularGaussian_map_real_mul]
  congr 1
  have he : (⟨(Real.sqrt (3*(W:ℝ)))^2,sq_nonneg _⟩ : ℝ≥0) = 3 * W := by
    apply NNReal.eq
    change (Real.sqrt (3*(W:ℝ)))^2 = ((3*(W:ℝ≥0):ℝ≥0):ℝ)
    rw [Real.sq_sqrt (by positivity)]
    norm_cast
  rw [he]
  change (3 * (W:ℝ≥0)) * (6 * (W:ℝ≥0))⁻¹ = 1/2
  have hw : (W:ℝ≥0) ≠ 0 := by positivity
  rw [← div_eq_mul_inv,div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem directionScale_row {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (hW : 0 < W) (V : Matrix I J ℂ) (hV : Vᴴ * V = 1) :
    MeasurePreserving (fun x : I → ℂ ↦ directionScale W • (x ᵥ* V))
      (Measure.pi (fun _ : I ↦ entryLaw W)) (directionGaussian J) := by
  have h : Vᵀ * Vᵀᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul,hV,Matrix.transpose_one]
  have hg : MeasurePreserving (fun x ↦ Vᵀ *ᵥ x) (directionGaussian I) (directionGaussian J) :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      map_circularGaussian_pi_mulVec _ Vᵀ h⟩
  have hr := hg.comp (measurePreserving_pi _ _ (fun _ : I ↦ directionScale_entry hW))
  have he (x : I → ℂ) : Vᵀ *ᵥ (fun i ↦ directionScale W * x i) =
      directionScale W • (x ᵥ* V) := by
    change Vᵀ *ᵥ (directionScale W • x) = _
    rw [Matrix.mulVec_smul,Matrix.mulVec_transpose]
  exact (show (fun x : I → ℂ ↦ directionScale W • (x ᵥ* V)) =
    (fun x ↦ Vᵀ *ᵥ x) ∘ (fun x : I → ℂ ↦ fun i ↦ directionScale W * x i)
      from funext fun x ↦ (he x).symm) ▸ hr

def DirectionRows.noise (R : DirectionRows i a p) (e : Site W n ↪ Site W L)
    (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) (Y : BandMatrix W L) : DirectionArray p :=
  directionScale W • (R.equations e Y * V)

def DirectionRows.EntryLaw (R : DirectionRows i a p) (e : Site W n ↪ Site W L)
    (μ : Measure (BandMatrix W L)) : Prop :=
  MeasurePreserving (R.equations e) μ (directionEntries W (RowOffPin p) (RevisedCoreIndex W a))

theorem DirectionRows.noise_law {R : DirectionRows i a p} {e : Site W n ↪ Site W L}
    {μ : Measure (BandMatrix W L)} (hr : R.EntryLaw e μ) (hW : 0 < W)
    (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) (hV : Vᴴ * V = 1) :
    MeasurePreserving (R.noise e V) μ (directionArrayLaw p) := by
  have h := measurePreserving_pi _ _ (fun _ : RowOffPin p ↦ directionScale_row hW V hV)
  exact h.comp hr

end NHBandPoisson


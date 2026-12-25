module

public import NHBandPoisson.PoissonProbeRowLaw

/-! Section 7.2, Step 1. On the marked row slice, averaging over the
independent replacement restores the original ordinary path law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem lintegral_probe_split {F : BandMatrix W ℓ → ℝ≥0∞}
    (hF : Measurable F) (i : Site W ℓ) :
    let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
    (∫⁻ A, F A ∂openMatrixLaw W ℓ) =
      ∫⁻ x, ∫⁻ y, F (assembleSplitBoxRow P i (x,y))
        ∂Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
        ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W) := by
  intro P
  have hM := (continuous_assembleSplitBoxRow P i).measurable
  have hG : Measurable (fun x ↦ F (assembleSplitBoxRow P i x)) := hF.comp hM
  rw [openMatrixLaw_eq_map_splitBoxRow W ℓ i,lintegral_map hF hM,lintegral_prod _ hG.aemeasurable]

theorem poissonPoleCount_marked_le (i : Site W ℓ) (z : ℂ) (ρ : ℝ) :
    boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (poissonPoleCount i ρ) z ≤
      ENNReal.ofReal (1 / Real.pi) * expectedOpenDiskCount W ℓ z ρ := by
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let e := Function.Embedding.subtype (fun j : Site W ℓ ↦ OpenAdjacent i.1 j.1)
  let F (Y : BandMatrix W ℓ) := ENNReal.ofReal (eigenvalueCountIn Y (ball z ρ) : ℝ)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_eigenvalueCountIn_real measurableSet_ball)
  let g (y : BoxRowExterior P i → ℂ) := ∫⁻ b, F (assembleSplitBoxRow P i (y,b)) ∂poissonProbeRowLaw i
  have he (y : BoxRowExterior P i → ℂ) (x : OpenRowColumns i → ℂ) :
      poissonPoleCount i ρ (z,addGaussianRow (assembleBoxRowExterior P i y) i e x) = g y := by
    apply lintegral_congr
    intro b
    change F ((assembleSplitBoxRow P i (y,x)).updateRow i (poissonProbeRow i b)) =
      F (assembleSplitBoxRow P i (y,b))
    rw [poissonProbeRow_update_spectral_slice]
  have hg : expectedOpenDiskCount W ℓ z ρ =
      ∫⁻ y, g y ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W) :=
    lintegral_probe_split hF i
  rw [hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  let Y := assembleBoxRowExterior P i y
  let a := fun j ↦ pinnedRowCandidate Y z i (e j)
  let v := gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) Y z i e
  change ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / v) / Real.pi) *
    (∫⁻ x, poissonPoleCount i ρ (z,addGaussianRow (assembleBoxRowExterior P i y) i e
      (gaussianRowAtAction a z x)) ∂poissonProbeRowLaw i) ≤ _
  simp_rw [he]
  rw [lintegral_const, measure_univ, mul_one]
  apply mul_le_mul_of_nonneg_right _ zero_le
  have hv : 0 ≤ v := by unfold v gaussianRowSpectralVariance; positivity
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hv)) Real.pi_pos.le)

theorem poissonPoleCount_bulk_le {δ C α : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hC : 0 ≤ C) (hupper : OpenBulkDensityUpper δ C M)
    (hW : 0 < W) (hℓ : 0 < ℓ) (hM : M ≤ ℓ) (i : Site W ℓ) (z : ℂ) (hz : z ∈ bulk δ)
    (hα : 0 < α) (hα' : α ≤ δ / 8) :
    boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i
      (poissonPoleCount i (poissonProbeRadius W ℓ α)) z ≤ ENNReal.ofReal (C * α ^ 2) := by
  let t := Real.sqrt ((W*ℓ:ℕ):ℝ)
  have h1 : 1 ≤ t := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos hW hℓ)
  have ht : 0 < t := zero_lt_one.trans_le h1
  have hs : t ^ 2 = ((W*ℓ:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have hsub : ball z (α/t) ⊆ bulk (δ/2) := by
    have h := unfolded_closedBall_subset_bulk hδ hδ'.le ht (u := 0) (r := α) hz (by
      rw [norm_zero,zero_add]
      exact (div_le_self hα.le h1).trans hα')
    simpa using ball_subset_closedBall.trans h
  refine (poissonPoleCount_marked_le i z _).trans ?_
  refine (mul_le_mul_of_nonneg_left (expectedOpenDiskCount_le_of_pointwise_density
    hW hℓ z (α/t) (ENNReal.ofReal C) fun w hw ↦ hupper W ℓ hW hM w (hsub hw)) zero_le).trans_eq ?_
  rw [complexVolume_ball_eq_ofReal z (by positivity : 0 ≤ α/t), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← hs]
  field_simp

end NHBandPoisson

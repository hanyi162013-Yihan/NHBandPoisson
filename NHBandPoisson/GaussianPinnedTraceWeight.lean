module

public import NHBandPoisson.PinnedSpectralWeight
public import NHBandPoisson.GaussianPinnedSpectralRegularity

/-! The pinned weight in the marked density is expressed using the
normalized outer product on the shared-noise sample space. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal NNReal Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_normalizedPinnedOuterProduct {Ω : Type*} [MeasurableSpace Ω]
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r : Ω → BandVector W ℓ)
    (hl : ∀ i, Measurable (fun x ↦ l x i)) (hr : ∀ i, Measurable (fun x ↦ r x i)) :
    Measurable (fun x ↦ normalizedPinnedOuterProduct R (l x) (r x)) := by
  let A (x : Ω) := activePinnedOuterProduct R (l x) (r x)
  have hA : Measurable A := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun x ↦ if R i.1 j.1 then l x i*r x j else 0)
    split
    · exact (hl i).mul (hr j)
    · exact measurable_const
  have hMass : Measurable (fun x ↦ matrixSquareMass (A x)) := by
    unfold matrixSquareMass
    exact Finset.measurable_fun_sum _ (fun j _ ↦ Finset.measurable_fun_sum _ (fun i _ ↦
      (hA.eval_matrix (i := i) (j := j)).norm.pow_const (2:ℕ)))
  have hNorm (x : Ω) : ‖A x‖=Real.sqrt (matrixSquareMass (A x)) := by
    rw [← frobenius_norm_sq_eq_matrixSquareMass,Real.sqrt_sq (norm_nonneg _)]
  have hInv : Measurable (fun x ↦ ‖A x‖⁻¹) := by
    simp only [hNorm]
    exact (Real.continuous_sqrt.measurable.comp hMass).inv
  exact hInv.smul hA

theorem measurable_normalizedPinnedOuterProduct_trace {Ω : Type*} [MeasurableSpace Ω]
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r : Ω → BandVector W ℓ)
    (hl : ∀ i, Measurable (fun x ↦ l x i)) (hr : ∀ i, Measurable (fun x ↦ r x i)) :
    Measurable (fun x ↦ (normalizedPinnedOuterProduct R (l x) (r x)).trace) := by
  have h := measurable_normalizedPinnedOuterProduct R l r hl hr
  simp only [Matrix.trace,Matrix.diag]
  exact Finset.measurable_fun_sum _ fun i _ ↦ h.eval_matrix (i := i) (j := i)

noncomputable def gaussianPinnedTrace (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : AdjacentRowColumns R a → ℂ) : ℂ :=
  (normalizedPinnedOuterProduct R (gaussianPinnedLeftCandidate (fun p ↦ R p.1.1 p.2.1) A z a ξ)
    (pinnedRowCandidate A z a)).trace

noncomputable def gaussianPinnedTraceWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : AdjacentRowColumns R a → ℂ) (k : ℕ) : ℝ :=
  gaussianRowExpFactor W z (fun j : AdjacentRowColumns R a ↦ pinnedRowCandidate A z a j.val) *
    (3*(W:ℝ)*‖gaussianPinnedTrace R A z a ξ‖^2)^k

theorem gaussianPinnedTraceWeight_nonneg (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : AdjacentRowColumns R a → ℂ) (k : ℕ) :
    0≤gaussianPinnedTraceWeight R A z a ξ k := by
  unfold gaussianPinnedTraceWeight gaussianRowExpFactor
  positivity

theorem measurable_boxTotalSpectralMark (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] :
    Measurable (fun p : ℂ × BandMatrix W ℓ ↦ boxTotalSpectralMark R p.2 p.1) := by
  let E (i : Site W ℓ) : AdjacentRowColumns R i ↪ Site W ℓ :=
    Function.Embedding.subtype (fun j : Site W ℓ ↦ R i.1 j.1)
  let F (i : Site W ℓ) (p : BandMatrix W ℓ × ℂ) := gaussianRowSpectralMark W p.1 p.2 i (E i)
  have hF (i : Site W ℓ) : Measurable (F i) := measurable_gaussianRowSpectralMark i (E i)
  change Measurable (fun p : ℂ × BandMatrix W ℓ ↦ ∑ i, F i p.swap)
  exact Finset.measurable_fun_sum _ fun i _ ↦ (hF i).comp measurable_swap

noncomputable def boxSpectralInversePowerMark (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (k : ℕ) (p : ℂ × BandMatrix W ℓ) : ℝ≥0∞ :=
  (boxTotalSpectralMark R p.2 p.1)⁻¹^k

theorem measurable_boxSpectralInversePowerMark (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (k : ℕ) :
    Measurable (boxSpectralInversePowerMark (W := W) R k) :=
  (measurable_boxTotalSpectralMark R).inv.pow_const k

theorem boxPinnedMarkedIntegrand_inversePower_eq_traceWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hR : ∀ b, R b b) (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ)
    (ξ : AdjacentRowColumns R a → ℂ) (k : ℕ)
    (hGood : (z,gaussianPinnedBoxMatrix (fun p ↦ R p.1.1 p.2.1) A z a ξ)∈boxSpectralRegularSet W ℓ) :
    boxPinnedMarkedIntegrand (fun p ↦ R p.1.1 p.2.1) a z (boxSpectralInversePowerMark R k) A ξ =
      ENNReal.ofReal (gaussianPinnedTraceWeight R A z a ξ k/Real.pi) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let J := AdjacentRowColumns R a
  let B := gaussianPinnedBoxMatrix P A z a ξ
  let f (j : J) := pinnedRowCandidate A z a j.val
  let e : J ↪ Site W ℓ := Function.Embedding.subtype (fun j : Site W ℓ ↦ P (a,j))
  have hNorm : 0<gaussianRowNorm f := zero_lt_one.trans_le
    (one_le_gaussianRowNorm_of_pin f ⟨a,hR _⟩ (pinnedRowCandidate_at_pin A z a))
  have hS : B.charpoly.Separable := hGood.1
  have hz : B.charpoly.IsRoot z := hGood.2.1
  have hM (j : Site W ℓ) : (principalMinor (shiftedBandMatrix B z) j).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff B j z).mp (hGood.2.2 j)
  have hl : pinnedRowCandidate Bᵀ z a=gaussianPinnedLeftCandidate P A z a ξ := by
    funext j
    exact (pinnedLeftFromRow_gaussianPinnedBoxMatrix P A z a j ξ).symm
  have hInv := inv_boxTotalSpectralMark_eq_normalizedTrace R hW hR B hS hz a hM
  dsimp only at hInv
  rw [hl,pinnedRowCandidate_gaussianPinnedBoxMatrix P A z a ξ] at hInv
  let v := gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z a e
  unfold boxPinnedMarkedIntegrand boxSpectralInversePowerMark
  change ENNReal.ofReal (Real.exp (-‖z‖^2/v)/Real.pi)*(boxTotalSpectralMark R B z)⁻¹^k=_
  rw [hInv,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
  unfold gaussianPinnedTraceWeight
  change ENNReal.ofReal (Real.exp (-‖z‖^2/v)/Real.pi*
    (3*(W:ℝ)*‖gaussianPinnedTrace R A z a ξ‖^2)^k)=
      ENNReal.ofReal (gaussianRowExpFactor W z f*(3*(W:ℝ)*‖gaussianPinnedTrace R A z a ξ‖^2)^k/Real.pi)
  have hExp : gaussianRowExpFactor W z f=Real.exp (-‖z‖^2/v) :=
    gaussianRowExpFactor_eq_markedFactor hW A z a e hNorm
  rw [hExp]
  apply congrArg ENNReal.ofReal
  ring

theorem ae_boxRowMarkedDensity_inversePower_eq_lintegral_traceWeight
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ))
    (hW : 0<W) (hR : ∀ b, R b b) (a : Site W ℓ) (k : ℕ)
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a)) :
    ∀ᵐ z : ℂ ∂volume,
      boxRowMarkedDensity (fun p ↦ R p.1.1 p.2.1) a (boxSpectralInversePowerMark R k) z =
      ∫⁻ p, ENNReal.ofReal (gaussianPinnedTraceWeight R p.1 z a p.2 k/Real.pi)
        ∂μ.prod (Measure.pi (fun _ : AdjacentRowColumns R a ↦ entryLaw W)) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  have h := ae_ae_gaussianPinnedBox_spectralRegular P μ hW a (hR _) hμ hS hC
  filter_upwards [h] with z hz
  rw [boxRowMarkedDensity_eq_lintegral_pinnedBox P a z μ hμ (measurable_boxSpectralInversePowerMark R k)]
  apply lintegral_congr_ae
  filter_upwards [hz] with p hp
  exact boxPinnedMarkedIntegrand_inversePower_eq_traceWeight R hW hR p.1 z a p.2 k hp

end NHBandPoisson

module

public import NHBandPoisson.PinnedCorrelationDecay
public import NHBandPoisson.PinnedResolventRatioDecay

/-! Uniform correlation bounds from the fractional moment estimates on
the two block geometries. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def eigenvectorCorrelationConstant (A C c : ℝ) : ℝ :=
  4*(9+A)*(31500*(max 1 C)^3*Real.exp c)^2*(2*(1+96/c))*Real.exp (c/96)

def BoxSpatialCorrelationBound (μ : Measure (BandMatrix W ℓ))
    (i : Site W ℓ) (d : Site W ℓ → Site W ℓ → ℕ) (δ p C c : ℝ) : Prop :=
  ∀ x y : Site W ℓ, ∀ S : Set ℂ, MeasurableSet S → S⊆bulk δ →
    let B := ENNReal.ofReal (C*(W:ℝ)^386*Real.exp (-c*d x y/(W:ℝ)^2))*(volume : Measure ℂ) S
    (∀ u v : Bool, (∫⁻ A,∑ j : Fin (Fintype.card (Site W ℓ)),
      unitEigenvectorCoordinateMark i x y u v (orderedEigenvalues A j,A)*
        S.indicator (fun _ ↦ (1:ℝ≥0∞)) (orderedEigenvalues A j) ∂μ)≤B) ∧
    ((∫⁻ A,∑ j : Fin (Fintype.card (Site W ℓ)),
      spectralProjectorCoordinateMark p x y (orderedEigenvalues A j,A)*
        S.indicator (fun _ ↦ (1:ℝ≥0∞)) (orderedEigenvalues A j) ∂μ)≤B)

set_option maxHeartbeats 1900000 in
theorem boxSpatialCorrelationBound_of_moments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b,R b b)
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ,∀ a,IsCoprime A.charpoly (principalMinor A a).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun e ↦ R e.1.1 e.2.1
      ∀ a,μ=((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a))
    (i : Site W ℓ) (d : Fin ℓ → Fin ℓ → ℕ) (ds : Site W ℓ → Site W ℓ → ℕ)
    (hSymm : ∀ a b,d a b=d b a) (hTri : ∀ a b c,d a c≤d a b+d b c)
    (hDist : ∀ a b,ds a b≤W*(d a.1 b.1+1))
    (hSum : ∀ b : Fin ℓ,∀ t : ℝ,0<t →
      (∑ k : Fin ℓ,Real.exp (-t*(d b k:ℝ)))≤2*(1+t⁻¹))
    {δ q A C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hA : 0≤A) (hc : 0<c)
    (hInv : ∀ z∈bulk δ,∀ a : Site W ℓ,pinnedWeightMean R μ a 2 z≤A*(W:ℝ)^140)
    (hVec : ∀ z∈bulk δ,∀ a x : Site W ℓ,∀ s : Bool,
      (∫⁻ b,scalarSquarePower (q/12) (gaussianPinnedSampleCoordinate R z a x s b)
        ∂gaussianPinnedSampleLaw R a μ)≤
        ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-(c/12)*d a.1 x.1/W))) :
    BoxSpatialCorrelationBound μ i ds δ (q/24) (eigenvectorCorrelationConstant A C c) (c/96) := by
  intro x y Ω hΩ hBulk
  let P : BoxEntrySupport W ℓ := fun e ↦ R e.1.1 e.2.1
  let T := 4*(9+A)*(W:ℝ)^140*(pinnedVectorPrefactor W C c)^2
  let t := c/48/(W:ℝ)
  let Q := (2*(1+96/c))*(W:ℝ)^2
  let K := ENNReal.ofReal (3*(W:ℝ))
  let E := ENNReal.ofReal (eigenvectorCorrelationConstant A C c*(W:ℝ)^386*
    Real.exp (-(c/96)*ds x y/(W:ℝ)^2))*(volume : Measure ℂ) Ω
  have hT : 0≤T := by unfold T; positivity
  have ht : 0<t := by unfold t; positivity
  have hQ : 0≤Q := by unfold Q; positivity
  have hκ : t/2=((c/12)/(W:ℝ))/8 := by unfold t; ring
  have hSiteSum : (∑ a : Site W ℓ,Real.exp (-(t/2)*(d x.1 a.1:ℝ)))≤Q := by
    rw [hκ]
    exact (sum_site_decay_le_of_block_decay (d x.1) _ _
      (hSum x.1 _ (by positivity))).trans (pinnedWeightDecaySumBound_le_quadratic hW hc)
  have hAll : ∀ᵐ z ∂(volume : Measure ℂ),∀ a : Site W ℓ,
      (∀ᵐ b ∂gaussianPinnedSampleLaw R a μ,(z,gaussianPinnedBoxMatrix P b.1 z a b.2)∈boxSpectralRegularSet W ℓ) ∧
      boxRowInverseWeightDensity R a 2 z=ENNReal.ofReal (pinnedWeightMean R μ a 2 z) := by
    apply ae_all_iff.mpr
    intro a
    exact (ae_ae_gaussianPinnedBox_spectralRegular P μ hW a (hR _) (hμ a) hS hC).and
      (ae_boxRowInverseWeightDensity_eq_pinnedWeightMean R μ hW hR a 2 hS hC (hμ a))
  have hMark (u v : Bool) {G : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hG : Measurable G)
      (hPoint : ∀ (z : ℂ) (B : BandMatrix W ℓ) (a : Site W ℓ), (z,B)∈boxSpectralRegularSet W ℓ →
        boxSpectralInversePowerMark R 1 (z,B)*G (z,B)≤(K+boxSpectralInversePowerMark R 1 (z,B))*
          ENNReal.ofReal (‖pinnedRowCandidate (eigenvectorSideMatrix u B) z a x‖^(q/24)*
            ‖pinnedRowCandidate (eigenvectorSideMatrix v B) z a y‖^(q/24))) :
      (∫⁻ B,∑ j : Fin (Fintype.card (Site W ℓ)),
        G (orderedEigenvalues B j,B)*Ω.indicator (fun _ ↦ (1:ℝ≥0∞)) (orderedEigenvalues B j) ∂μ)≤E := by
    have hPins : ∀ᵐ z ∂(volume : Measure ℂ),z∈bulk δ → ∀ a : Site W ℓ,
        boxRowMarkedDensity P a (fun e ↦ boxSpectralInversePowerMark R 1 e*G e) z ≤
          ENNReal.ofReal (T*Real.exp (-t*((d a.1 x.1:ℝ)+(d a.1 y.1:ℝ)))) := by
      filter_upwards [hAll] with z hz
      intro hzBulk a
      have hInv' : boxRowInverseWeightDensity R a 2 z≤ENNReal.ofReal (A*(W:ℝ)^140) := by
        rw [(hz a).2]
        exact ENNReal.ofReal_le_ofReal (hInv z hzBulk a)
      exact boxRowCorrelationDensity_spatial_le R hW μ z a x y u v hq.le d hA hc.le hG
        (hμ a) (hz a).1 (fun B hB ↦ hPoint z B a hB) hInv' (hVec z hzBulk a)
    refine (lintegral_boxMatrixMark_on_bulk_le_of_pins R hW hℓ hR μ hS hC hμ hG ht.le hT
      d hSymm hTri x y hSiteSum hPins hΩ hBulk).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hRate : -(t/2)*(d x.1 y.1:ℝ)=-(c/96)*(d x.1 y.1:ℝ)/W := by unfold t; ring
    rw [hRate]
    refine (mul_le_mul_of_nonneg_left (exp_decay_block_le_site hW (by positivity : 0≤c/96) (hDist x y))
      (mul_nonneg hT hQ)).trans_eq ?_
    unfold T Q pinnedVectorPrefactor eigenvectorCorrelationConstant
    ring
  refine ⟨?_,?_⟩
  · intro u v
    apply hMark u v (measurable_unitEigenvectorCoordinateMark i x y u v)
    intro z B a hb
    exact mul_le_mul' (le_add_of_nonneg_left zero_le)
      (unitEigenvectorCoordinateMark_le_pinnedPower B z i a x y u v hb (by positivity) (by linarith))
  · exact hMark false true (measurable_spectralProjectorCoordinateMark (q/24) x y) (fun z B a hb ↦
      inverseWeight_mul_spectralProjectorCoordinateMark_le R hW hR B z a x y hb (by positivity) (by linarith))

end NHBandPoisson

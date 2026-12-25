module

public import NHBandPoisson.PinnedEigenvectorMagnitude
public import NHBandPoisson.GammaAdjugateMark

/-! Volume-unweighted eigenvector and spectral-projector coordinates
are bounded by products of pinned coordinates in the row averaging law. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem unitEigenvectorCoordinateMark_le_pinnedPower (A : BandMatrix W ℓ) (z : ℂ)
    (i a x y : Site W ℓ) (u v : Bool) (hReg : (z,A)∈boxSpectralRegularSet W ℓ)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    unitEigenvectorCoordinateMark i x y u v (z,A)≤
      ENNReal.ofReal (‖pinnedRowCandidate (eigenvectorSideMatrix u A) z a x‖^p*
        ‖pinnedRowCandidate (eigenvectorSideMatrix v A) z a y‖^p) := by
  have hM (b : Site W ℓ) : (principalMinor (shiftedBandMatrix A z) b).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff A b z).mp (hReg.2.2 b)
  have hPin (side : Bool) (b : Site W ℓ) :
      pinnedUnitMagnitude (eigenvectorSideMatrix side A) z i b=
        pinnedUnitMagnitude (eigenvectorSideMatrix side A) z a b := by
    apply pinnedUnitMagnitude_eq_of_isRoot
    · simpa only [eigenvectorSideMatrix_charpoly] using hReg.2.1
    · simpa only [eigenvectorSideMatrix_principalMinor_det] using hM i
    · simpa only [eigenvectorSideMatrix_principalMinor_det] using hM a
  let X := pinnedUnitMagnitude (eigenvectorSideMatrix u A) z a x
  let Y := pinnedUnitMagnitude (eigenvectorSideMatrix v A) z a y
  have hX₀ : 0≤X := pinnedUnitMagnitude_nonneg ..
  have hY₀ : 0≤Y := pinnedUnitMagnitude_nonneg ..
  have hX₁ : X≤1 := pinnedUnitMagnitude_le_one ..
  have hY₁ : Y≤1 := pinnedUnitMagnitude_le_one ..
  unfold unitEigenvectorCoordinateMark
  change ENNReal.ofReal (pinnedUnitMagnitude (eigenvectorSideMatrix u A) z i x*
    pinnedUnitMagnitude (eigenvectorSideMatrix v A) z i y)≤_
  rw [hPin,hPin]
  apply ENNReal.ofReal_le_ofReal
  change X*Y≤_
  calc
    _ ≤ (X*Y)^p := by
      have hXY : X*Y≤1 := mul_le_one₀ hX₁ hY₀ hY₁
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg hX₀ hY₀) hXY hp hp'
    _ = X^p*Y^p := Real.mul_rpow hX₀ hY₀
    _ ≤ _ := by
      gcongr
      · exact pinnedUnitMagnitude_le_pinned ..
      · exact pinnedUnitMagnitude_le_pinned ..

noncomputable def spectralProjectorCoordinateMark (p : ℝ) (x y : Site W ℓ)
    (q : ℂ × BandMatrix W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖spectralResidueProjector q.2 q.1 x y‖^p)

theorem measurable_spectralProjectorCoordinateMark (p : ℝ) (x y : Site W ℓ) :
    Measurable (spectralProjectorCoordinateMark p x y) := by
  let S (q : ℂ × BandMatrix W ℓ) := q.2-q.1 • (1 : BandMatrix W ℓ)
  have hS : Continuous S := continuous_snd.sub (continuous_fst.smul continuous_const)
  have hN := ((hS.matrix_adjugate).matrix_elem x y).norm.measurable
  have hD := (((continuous_charpoly_coeff 1).comp hS).norm).measurable
  unfold spectralProjectorCoordinateMark
  simp_rw [norm_spectralResidueProjector_eq_shiftedAdjugate]
  exact ENNReal.measurable_ofReal.comp ((hN.div hD).pow_const p)

private theorem div_rpow_le_add_of_sq_bound {γ k t p : ℝ}
    (hγ : 0≤γ) (hk : 0≤k) (ht : 0<t) (hB : γ≤k*t^2) (hp : 0≤p) (hp' : p≤2) :
    γ/t^p≤k+γ := by
  by_cases h : 1≤t
  · exact (div_le_self hγ (Real.one_le_rpow h hp)).trans (le_add_of_nonneg_left hk)
  · have ht' := Real.rpow_pos_of_pos ht p
    have hPow : t^2≤t^p := by
      rw [← Real.rpow_ofNat]
      exact Real.rpow_le_rpow_of_exponent_ge ht (lt_of_not_ge h).le hp'
    calc
      _ ≤ k := (div_le_iff₀ ht').mpr (hB.trans (mul_le_mul_of_nonneg_left hPow hk))
      _ ≤ _ := le_add_of_nonneg_right hγ

set_option maxHeartbeats 1100000 in
theorem inverseWeight_mul_spectralProjectorCoordinateMark_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hR : ∀ b,R b b)
    (A : BandMatrix W ℓ) (z : ℂ) (a x y : Site W ℓ) (hReg : (z,A)∈boxSpectralRegularSet W ℓ)
    {p : ℝ} (hp : 0≤p) (hp' : p≤2) :
    boxSpectralInversePowerMark R 1 (z,A)*spectralProjectorCoordinateMark p x y (z,A)≤
      (ENNReal.ofReal (3*(W:ℝ))+boxSpectralInversePowerMark R 1 (z,A))*
        ENNReal.ofReal (‖pinnedRowCandidate A z a x‖^p*‖pinnedRowCandidate Aᵀ z a y‖^p) := by
  let r := pinnedRowCandidate A z a
  let l := pinnedRowCandidate Aᵀ z a
  let B := activePinnedOuterProduct R l r
  let s : ℂ := ∑ j, r j*l j
  let k : ℝ := 3*(W:ℝ)
  let γ := k*‖s‖^2/‖B‖^2
  have hM (j : Site W ℓ) : (principalMinor (shiftedBandMatrix A z) j).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff A j z).mp (hReg.2.2 j)
  have hB : 1≤‖B‖ := one_le_norm_activePinnedOuterProduct R l r a (hR _)
    (pinnedRowCandidate_at_pin ..) (pinnedRowCandidate_at_pin ..)
  have hP (j t : Site W ℓ) : spectralResidueProjector A z j t=r j*l t/s :=
    spectralResidueProjector_entry_eq_pinnedProduct_div A hReg.1 hReg.2.1 a j t (hM a)
  have hs : s≠0 := fun he ↦ spectralResidueProjector_diag_ne_zero A hReg.1 hReg.2.1 a (hM a) (by rw [hP,he,div_zero])
  have hs₀ : 0<‖s‖ := norm_pos_iff.mpr hs
  have hk : 0<k := by unfold k; positivity
  have hB₀ : 0<‖B‖ := zero_lt_one.trans_le hB
  have hγ : 0≤γ := by unfold γ; positivity
  have hγB : γ≤k*‖s‖^2 := div_le_self (by positivity)
    (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hB 2)
  have hInv : boxSpectralInversePowerMark R 1 (z,A)=ENNReal.ofReal γ := by
    unfold boxSpectralInversePowerMark
    simp only [pow_one]
    rw [boxTotalSpectralMark_eq_pinnedMass R hW A hReg.1 hReg.2.1 a hM]
    change (ENNReal.ofReal (‖B‖^2/(k*‖s‖^2)))⁻¹=ENNReal.ofReal γ
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),inv_div]
  have hN : ‖spectralResidueProjector A z x y‖^p=‖r x‖^p*‖l y‖^p/‖s‖^p := by
    rw [hP,norm_div,norm_mul,Real.div_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  unfold spectralProjectorCoordinateMark
  rw [hInv]
  change ENNReal.ofReal γ*ENNReal.ofReal (‖spectralResidueProjector A z x y‖^p)≤
    (ENNReal.ofReal k+ENNReal.ofReal γ)*ENNReal.ofReal (‖r x‖^p*‖l y‖^p)
  rw [← ENNReal.ofReal_add hk.le hγ,← ENNReal.ofReal_mul hγ,← ENNReal.ofReal_mul (add_nonneg hk.le hγ),hN]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (γ/‖s‖^p)*(‖r x‖^p*‖l y‖^p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_rpow_le_add_of_sq_bound hγ hk.le hs₀ hγB hp hp') (by positivity)

end NHBandPoisson

module

public import NHBandPoisson.BandPairStableDensity
public import NHBandPoisson.BoxMarkedRadialMass
public import NHBandPoisson.OpenMultipleHitCompanion

/-! At almost every gap the marked pair density has finite mass on
every bounded center disk. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

private theorem boxRowMarkedDensity_one_le_inv_pi (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (z : ℂ) :
    boxRowMarkedDensity P i (fun _ ↦ 1) z≤ENNReal.ofReal (1/Real.pi) := by
  let ν := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let a (x : BoxRowExterior P i → ℂ) := Real.exp
    (-‖z‖^2/(2*(exteriorRowComponentVariance P z i x:ℝ)))
  unfold boxRowMarkedDensity gaussianRowMarkedIntensity
  simp only [lintegral_const,measure_univ,mul_one]
  change (∫⁻ x,ENNReal.ofReal (a x/Real.pi) ∂ν)≤_
  calc
    _ ≤ ∫⁻ _x,ENNReal.ofReal (1/Real.pi) ∂ν := by
      apply lintegral_mono
      intro x
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) Real.pi_pos.le)
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

theorem bandRowPairGapMeasure_prod_univ_le (Spt : BandPairSupport ℓ) (hW : 0<W) (hReg : BandPairRegularLaw Spt W) (i : Site W ℓ)
    {S : Set ℂ} (hS : MeasurableSet S) :
    bandRowPairGapMeasure Spt i (S ×ˢ (Set.univ : Set ℂ)) ≤
      (Fintype.card (Site W ℓ):ℝ≥0∞)*ENNReal.ofReal (1/Real.pi)*volume S := by
  classical
  let J := PairEigenLabel W ℓ
  let N := (Fintype.card (Site W ℓ):ℝ≥0∞)
  let P := Spt.entries W
  let H : ℂ × BandMatrix W ℓ → ℝ≥0∞ := (Prod.fst ⁻¹' S).indicator (fun _ ↦ 1)
  let G : ℂ × ℂ → ℝ≥0∞ := (S ×ˢ (Set.univ : Set ℂ)).indicator (fun _ ↦ 1)
  have hH : Measurable H := measurable_const.indicator (measurable_fst hS)
  have hG : Measurable G := measurable_const.indicator (hS.prod MeasurableSet.univ)
  have hM : Measurable (boxRowMarkedSpectralSum P i H) := measurable_boxRowMarkedSpectralSum P i hH
  rw [← lintegral_indicator_one (hS.prod MeasurableSet.univ)]
  change (∫⁻ p,G p ∂bandRowPairGapMeasure Spt i)≤N*ENNReal.ofReal (1/Real.pi)*volume S
  rw [lintegral_bandRowPairGapMeasure Spt i hG]
  calc
    _ ≤ ∫⁻ A,N*boxRowMarkedSpectralSum P i H A ∂bandPairMatrixLaw Spt W := by
      apply lintegral_mono
      intro A
      change (∑ j : J, ∑ k : J, bandRowPairGapWeight Spt i j A*
          (if j=k then 0 else G (pairGapPoint j k A))) ≤ N*boxRowMarkedSpectralSum P i H A
      unfold boxRowMarkedSpectralSum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      let z := orderedEigenvalues A j
      have hPoint (k : J) : G (pairGapPoint j k A)=H (z,A) := by
        by_cases h : z∈S <;> simp [G,H,z,pairGapPoint,h]
      simp_rw [hPoint]
      calc
        _ ≤ ∑ _k : J, bandRowPairGapWeight Spt i j A*H (z,A) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (by split <;> simp) zero_le
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          have hJ : Fintype.card J = Fintype.card (Site W ℓ) := Fintype.card_fin _
          rw [hJ]
          rfl
    _ = N*∫⁻ z in S,boxRowMarkedDensity P i (fun _ ↦ 1) z := by
      rw [lintegral_const_mul _ hM,lintegral_boxRowMarkedSpectralSum P hW i (Spt.diagonal _) (bandPairMatrixLaw Spt W)
        (bandPairMatrixLaw_eq_map_splitRow Spt i) (hReg.mono fun _ h ↦ h.1) hH,
        boxRowMarkedDensity_first_indicator,lintegral_indicator hS]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ zero_le
      refine (lintegral_mono (fun z ↦ boxRowMarkedDensity_one_le_inv_pi P i z)).trans_eq ?_
      rw [lintegral_const,Measure.restrict_apply_univ]

theorem ae_bandMarkedPairStableGapDensity_locally_finite (Spt : BandPairSupport ℓ) (hW : 0<W) (hReg : BandPairRegularLaw Spt W) (i a : Site W ℓ) :
    ∀ᵐ g : ℂ ∂volume, ∀ z : ℂ, ∀ R : ℝ,
      (∫⁻ x in ball z R,bandMarkedPairStableGapDensity Spt i a (x,g))≠⊤ := by
  let D := bandMarkedPairStableGapDensity Spt i a
  have hD := measurable_bandMarkedPairStableGapDensity Spt i a
  have hμ := bandRowPairGapMeasure_eq_withStableDensity Spt hW hReg i a
  have hNat (n : ℕ) : ∀ᵐ g : ℂ ∂volume,
      (∫⁻ x in ball (0:ℂ) (n:ℝ),D (x,g))≠⊤ := by
    let T := ball (0:ℂ) (n:ℝ)
    let J (g : ℂ) := ∫⁻ x in T,D (x,g)
    have hJ : Measurable J := (hD.comp measurable_swap).lintegral_prod_right'
    have hM : (∫⁻ g,J g)≠⊤ := by
      have hEq : bandRowPairGapMeasure Spt a (T ×ˢ (Set.univ : Set ℂ))=∫⁻ g,J g := by
        rw [hμ,withDensity_apply _ (measurableSet_ball.prod MeasurableSet.univ),
          ← Measure.prod_restrict T Set.univ,Measure.restrict_univ]
        exact lintegral_prod_symm D hD.aemeasurable
      rw [← hEq]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) measure_ball_lt_top.ne)
        (bandRowPairGapMeasure_prod_univ_le Spt hW hReg a measurableSet_ball)
    exact (ae_lt_top hJ hM).mono (fun _ hh ↦ hh.ne)
  filter_upwards [ae_all_iff.mpr hNat] with g hg z R
  obtain ⟨n,hn⟩ := exists_nat_gt (‖z‖+R)
  have hsub : ball z R⊆ball (0:ℂ) (n:ℝ) := by
    intro x hx
    have hx' : dist x z<R := hx
    change dist x 0<(n:ℝ)
    rw [← dist_zero_right z] at hn
    linarith only [dist_triangle x z 0,hn,hx']
  exact ne_top_of_le_ne_top (hg n)
    (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)

end NHBandPoisson

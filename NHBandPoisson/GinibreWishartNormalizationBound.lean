module

public import NHBandPoisson.GinibreScaledWishartDensity
public import NHBandPoisson.GinibreWishartDensityGap

/-! A lower bound on the mass near the saddle gives a normalized density gap on box faces. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

theorem ginibreWishartWeight_mul_det_pow (n : ℕ) (A : M) (hA : A.PosDef) :
    (Real.exp (-((k+n:ℕ):ℝ)*A.trace.re)*A.det.re^n)*A.det.re^k =
      Real.exp (-((k+n:ℕ):ℝ)*(A.trace.re-Real.log A.det.re)) := by
  have h := (Complex.pos_iff.mp hA.det_pos).1
  rw [mul_assoc,← pow_add,add_comm n k,← Real.exp_log h,← Real.exp_nat_mul,
    ← Real.exp_add,Real.log_exp]
  congr 1
  ring

private theorem exists_ginibreWishartSaddleBall {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ Metric.ball (hermitianMatrixReadout (1:M)) r,
      let A := hermitianMatrixOfCoordinates x
      A.PosDef ∧ A.det.re ≤ 2 ∧ A.trace.re-Real.log A.det.re ≤ (k:ℝ)+δ := by
  let x₀ := hermitianMatrixReadout (1:M)
  let A (x : H) := hermitianMatrixOfCoordinates x
  have h₀ : A x₀ = (1:M) := hermitianMatrixOfCoordinates_readout _ Matrix.isHermitian_one
  have hA : Continuous A := continuous_hermitianMatrixOfCoordinates k
  have hD : Continuous (fun x ↦ (A x).det.re) := Complex.continuous_re.comp hA.matrix_det
  have hT : Continuous (fun x ↦ (A x).trace.re) := Complex.continuous_re.comp hA.matrix_trace
  have hD₀ : (A x₀).det.re=1 := by simp [h₀]
  have hT₀ : (A x₀).trace.re=(k:ℝ) := by simp [h₀]
  have hLog : ContinuousAt (fun x ↦ Real.log (A x).det.re) x₀ :=
    (Real.continuousAt_log (by rw [hD₀]; norm_num)).comp hD.continuousAt
  have hGap : ∀ᶠ x in 𝓝 x₀, (A x).trace.re-Real.log (A x).det.re < (k:ℝ)+δ := by
    apply (hT.continuousAt.sub hLog).eventually_lt continuousAt_const
    simp [hD₀,hT₀,hδ]
  have hDet : ∀ᶠ x in 𝓝 x₀, (A x).det.re < 2 := by
    apply hD.continuousAt.eventually_lt continuousAt_const
    rw [hD₀]
    norm_num
  have hNear : ∀ᶠ x in 𝓝 x₀, (k:ℝ)*‖A x-(1:M)‖ < 1 := by
    apply (((hA.sub continuous_const).norm.const_mul (k:ℝ)).continuousAt).eventually_lt
      continuousAt_const
    simp [h₀]
  have h : ∀ᶠ x in 𝓝 x₀, (A x).PosDef ∧ (A x).det.re≤2 ∧
      (A x).trace.re-Real.log (A x).det.re≤(k:ℝ)+δ := by
    filter_upwards [hGap,hDet,hNear] with x hg hd hn
    exact ⟨posDef_of_entrywise_near_one _ (isHermitian_hermitianMatrixOfCoordinates x) hn, hd.le, hg.le⟩
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r,hr,fun x hx ↦ hR hx⟩

/-- A fixed positive-volume saddle neighborhood controls the normalization up to an
arbitrarily small loss in the exponential rate. -/
theorem exists_ginibreScaledWishartDensityConstant_le (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ n : ℕ,
      ginibreScaledWishartDensityConstant ((k+n:ℕ):ℝ) k n ≤
        c*ENNReal.ofReal (Real.exp (((k+n:ℕ):ℝ)*((k:ℝ)+δ))) := by
  classical
  obtain ⟨r,hr,hB⟩ := exists_ginibreWishartSaddleBall (k:=k) hδ
  let B := Metric.ball (hermitianMatrixReadout (1:M)) r
  let m := (volume : Measure H) B
  let μ := (volume : Measure (Fin k → ℝ))
  let ν := (volume : Measure (FlagLowerEntry k → ℂ))
  let _ : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (Fin k → ℝ)).IsAddHaarMeasure)
  let _ : ν.IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (FlagLowerEntry k → ℂ)).IsAddHaarMeasure)
  let _ : (volume : Measure H).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  have hm : m ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hm' : m ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨ENNReal.ofReal ((2:ℝ)^k) * m⁻¹,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr hm),?_⟩
  intro n
  let w : ℝ := ((k+n:ℕ):ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (by omega)
  let C := ginibreScaledWishartDensityConstant w k n
  let α := Real.exp (-w*((k:ℝ)+δ)) / (2:ℝ)^k
  let β := ENNReal.ofReal ((2:ℝ)^k * Real.exp (w*((k:ℝ)+δ)))
  have hLocal (x : H) (hx : x ∈ B) : ENNReal.ofReal α ≤ ginibreScaledWishartWeight w n x := by
    let A := hermitianMatrixOfCoordinates x
    obtain ⟨hp,hd,hg⟩ := hB x hx
    have hp' : 0 ≤ A.det.re := (Complex.pos_iff.mp hp.det_pos).1.le
    unfold ginibreScaledWishartWeight
    change _ ≤ if A.PosDef then _ else 0
    rw [ite_eq_left hp]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
    calc
      _ ≤ Real.exp (-w*(A.trace.re-Real.log A.det.re)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr hw.le))
      _ = (Real.exp (-w*A.trace.re)*A.det.re^n)*A.det.re^k :=
        (ginibreWishartWeight_mul_det_pow n A hp).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' hd _) (by positivity)
  have hMass : C*(ENNReal.ofReal α*m) ≤ 1 := by
    have hLower := lintegral_mono (μ := (volume : Measure H))
      (f := B.indicator (fun _ : H ↦ ENNReal.ofReal α))
      (g := ginibreScaledWishartWeight w n) (fun x ↦ by
        by_cases hx : x ∈ B
        · simpa only [indicator_of_mem hx] using hLocal x hx
        · simp [indicator_of_notMem hx])
    rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet] at hLower
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw w (k+n) k) := by
      unfold ginibreScaledWishartLaw
      exact (Measure.isProbabilityMeasure_map_iff
        (μ:=complexWishartLaw (k+n) k) (measurable_const_smul w⁻¹).aemeasurable).mpr inferInstance
    have hOne := lintegral_ginibreScaledWishartLaw_eq_density w hw k n
      (f := fun _ ↦ 1) measurable_const
    simp only [lintegral_const,measure_univ,mul_one] at hOne
    exact (mul_le_mul_right hLower C).trans_eq hOne.symm
  have hInv : ENNReal.ofReal α * β = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ α)]
    have hE := Real.exp_add (-w*((k:ℝ)+δ)) (w*((k:ℝ)+δ))
    rw [show -w*((k:ℝ)+δ)+w*((k:ℝ)+δ)=0 by ring,Real.exp_zero] at hE
    have hRatio : Real.exp (-w*((k:ℝ)+δ))/(2:ℝ)^k * ((2:ℝ)^k*Real.exp (w*((k:ℝ)+δ))) = 1 := by
      calc
        _ = Real.exp (-w*((k:ℝ)+δ))*Real.exp (w*((k:ℝ)+δ)) := by field_simp
        _ = 1 := hE.symm
    rw [hRatio,ENNReal.ofReal_one]
  have h := mul_le_mul_left hMass (β*m⁻¹)
  have hCancel : C*(ENNReal.ofReal α*m)*(β*m⁻¹)=C := by
    calc
      _ = C*(ENNReal.ofReal α*β)*(m*m⁻¹) := by ring
      _ = C := by rw [hInv,ENNReal.mul_inv_cancel hm hm',mul_one,mul_one]
  rw [hCancel,one_mul] at h
  change C ≤ _
  exact h.trans_eq (by
    unfold β
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^k)]
    ring)

end NHBandPoisson

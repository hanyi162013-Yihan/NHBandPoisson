module

public import NHBandPoisson.PoissonTiltBranch

/-! Normalization of the individual branch laws in §4.1, Step 1.
The exponential reweighting removes precisely the tilt of the omitted
share. Both measures can then be normalized by their own total mass. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

/-- The conditional Gibbs weight has strictly positive finite mass on
either branch, including at both endpoints of the share interval. -/
theorem probe_branch_mass (hW : 45 ≤ W) (r : Fin (n+1)) (b : Bool) {δ q u : ℝ}
    (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ)) (_hu : u ∈ Icc (0:ℝ) 1) :
    let μ := growingDensityPinnedBranchTiltedMeasure W r b q u
    μ univ ≠ 0 ∧ μ univ ≠ ⊤ := by
  -- The partition function is positive and finite for every real tilt.
  let μ := growingDensityPinnedBranchBaseMeasure W r b q
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_growingDensityPinnedBranchBaseMeasure (by omega) r b hδ hq hw
  have : NeZero μ :=
    neZero_growingDensityPinnedBranchBaseMeasure (by omega) r b hδ hq hw
  have hZ := growingDensityPinPartition_pos μ (Nat.cast_nonneg (α:=ℝ) W)
    (measurable_growingDensityIncrementTilt r q)
    (.of_forall (growingDensityIncrementTilt_mem_Icc r hq.1)) u
  dsimp only
  rw [growingDensityPinnedBranchTiltedMeasure_univ r b hq.1]
  exact ⟨(ENNReal.ofReal_pos.mpr hZ).ne',ENNReal.ofReal_ne_top⟩

/-- Multiplying by exp(−Wtu), with t = 3q/Dᵣ, restores the coefficient
q at the deleted row. This identity precedes normalization. -/
theorem probe_branch_reweight (W : ℕ) (r : Fin (n+1)) (b : Bool) (q u : ℝ) :
    (growingDensityPinnedBranchTiltedMeasure W r b q u).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (-(W:ℝ)*growingDensityIncrementTilt r q y*u))) =
    growingDensityPinnedBranchTiltedMeasure W r b q 0 := by
  have ht := measurable_growingDensityIncrementTilt r q
  unfold growingDensityPinnedBranchTiltedMeasure
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  ring_nf

/-- Starting with the conditional probability law, applying the negative
tilt and normalizing again gives the conditional law at zero share. -/
theorem probe_branch_reweight_normalized (hW : 45 ≤ W) (r : Fin (n+1)) (b : Bool)
    {δ q u : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ))
    (hu : u ∈ Icc (0:ℝ) 1) :
    let μ := growingDensityPinnedBranchTiltedMeasure W r b q u
    let ν := growingDensityPinnedBranchTiltedMeasure W r b q 0
    let θ := ((μ univ)⁻¹ • μ).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (-(W:ℝ)*growingDensityIncrementTilt r q y*u)))
    (θ univ)⁻¹ • θ = (ν univ)⁻¹ • ν := by
  obtain ⟨h0,ht⟩ := probe_branch_mass hW r b hδ hq hw hu
  dsimp only
  rw [withDensity_smul_measure,probe_branch_reweight,Measure.smul_apply,smul_eq_mul,
    smul_smul,ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.mpr ht))
      (.inl (ENNReal.inv_ne_top.mpr h0)),inv_inv,mul_right_comm,
      ENNReal.mul_inv_cancel h0 ht,one_mul]

/-- An unnormalized Laplace bound yields integrability and the ordinary
expectation bound under the normalized probability law. -/
theorem probe_branch_moment_normalized (μ : Measure (Fin n → ℝ)) (r j : Fin (n+1))
    {p B : ℝ} (hμ : μ univ ≠ 0 ∧ μ univ ≠ ⊤) (hB : 0≤B)
    (h : (∫⁻ y,probeTiltTest r j p y ∂μ) ≤ ENNReal.ofReal B * μ univ) :
    let ν := (μ univ)⁻¹ • μ
    IsProbabilityMeasure ν ∧ Integrable (fun y ↦ Real.exp (-p * probeLogRatio r j y)) ν ∧
      (∫ y, Real.exp (-p * probeLogRatio r j y) ∂ν) ≤ B := by
  intro ν
  have hProb : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = (μ univ)⁻¹ • μ from rfl,Measure.smul_apply,smul_eq_mul,
      ENNReal.inv_mul_cancel hμ.1 hμ.2]
  let F (y : Fin n → ℝ) := Real.exp (-p * probeLogRatio r j y)
  have hF : Measurable F := ((continuous_probeLogRatio r j).measurable.const_mul (-p)).exp
  have h0 : 0 ≤ᵐ[ν] F := .of_forall fun _ ↦ Real.exp_nonneg _
  have hI : (∫⁻ y, ENNReal.ofReal (F y) ∂ν) ≤ ENNReal.ofReal B := by
    change (∫⁻ y, probeTiltTest r j p y ∂(μ univ)⁻¹ • μ) ≤ _
    rw [lintegral_smul_measure,smul_eq_mul]
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [mul_left_comm,ENNReal.inv_mul_cancel hμ.1 hμ.2,mul_one]
  have hInt : Integrable F ν := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h0).mpr (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hProb,hInt,(ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hInt h0).trans_le hI)⟩

end NHBandPoisson

module

public import NHBandPoisson.GinibreFrameClosedLikelihood
public import NHBandPoisson.GinibreFrameRelativePartition

/-! The normalized positive-frame law in additive tangent samples.
Its normalizing mass is the positive partition in tangent units. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameTrueTangentMeasure (k n W : ℕ) (q : ℝ) :
    Measure (GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
  (ginibrePositiveFrameTangentGaussian (k+1) n q W).withDensity
    (ginibreFrameClosedLikelihood W q ∘ ginibreFrameTangentFreeCoordinates)

def ginibreFrameNormalizedTrueTangentMeasure (k n W : ℕ) (q : ℝ) :
    Measure (GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
  let ν := ginibreFrameTrueTangentMeasure k n W q
  (ν Set.univ)⁻¹ • ν

theorem isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure {W : ℕ} {q : ℝ}
    (h₀ : ginibreFrameTrueTangentMeasure k n W q Set.univ≠0)
    (h₁ : ginibreFrameTrueTangentMeasure k n W q Set.univ≠⊤) :
    IsProbabilityMeasure (ginibreFrameNormalizedTrueTangentMeasure k n W q) := by
  constructor
  rw [ginibreFrameNormalizedTrueTangentMeasure,Measure.smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel h₀ h₁]

theorem setLIntegral_ginibreFrameNormalizedTrueTangentMeasure
    (W : ℕ) (q : ℝ) {s : Set U} (hs : MeasurableSet s) {f : U → ℝ≥0∞} (hf : Measurable f) :
    let ν := ginibreFrameTrueTangentMeasure k n W q
    let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
    (∫⁻ x in s, f x ∂ginibreFrameNormalizedTrueTangentMeasure k n W q) =
      (ν Set.univ)⁻¹ * ∫⁻ x in s,
        ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x)*f x ∂μ := by
  intro ν μ
  have h := (measurable_ginibreFrameClosedLikelihood W q).comp
    (measurable_ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n))
  unfold ginibreFrameNormalizedTrueTangentMeasure ginibreFrameTrueTangentMeasure
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ h hf]
  rfl

theorem exists_ginibreFrameTrueTangentMeasure_univ_bounds
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ W₀ : ℕ, ∃ η > (0:ℝ),
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W → ((n+1:ℝ)/W)≤η →
        ∀ {q : ℝ}, 0≤q → q≤1-δ →
        let m := ginibreFrameTrueTangentMeasure k n W q Set.univ
        (2:ℝ≥0∞)⁻¹≤m ∧ m≠⊤ := by
  obtain ⟨W₀,a,ha,C,hC,hRel⟩ := exists_ginibrePositiveFramePartition_relative_error_le hδ hδ' k
  let η := min a (1/(2*C))
  refine ⟨W₀,η,lt_min ha (by positivity),?_⟩
  intro n W hL hWidth hW hh q hq hBulk m
  let P := ginibrePositiveFramePartition (k:=k+1) (n:=n) W q
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  obtain ⟨hP,hRel'⟩ := hRel n W hL hWidth (hh.trans (min_le_left _ _)) hq hBulk
  obtain ⟨hZ,hZ',_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=n)
    hq hδ hδ' hBulk (by exact_mod_cast hW : 0<(W:ℝ))
  have hEq : P=Z*m := by
    unfold m ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood
      W hq hδ hδ' hBulk hW
  have hM : m≠⊤ := by
    intro h
    change P≠⊤ at hP
    rw [hEq,h,ENNReal.mul_top hZ] at hP
    exact hP rfl
  have hRealEq : P.toReal/Z.toReal=m.toReal := by
    rw [hEq,ENNReal.toReal_mul,mul_div_cancel_left₀ _ (ENNReal.toReal_pos hZ hZ').ne']
  have hSmall := (le_div_iff₀ (show 0<2*C by positivity)).mp (hh.trans (min_le_right _ _))
  have hHalf : (1/2:ℝ)≤m.toReal := by
    change |P.toReal/Z.toReal-1|≤C*((n+1:ℝ)/W) at hRel'
    rw [hRealEq] at hRel'
    have h := (abs_le.mp hRel').1
    nlinarith only [hSmall,h]
  have hTwo : (2:ℝ≥0∞)⁻¹=ENNReal.ofReal (1/2) := by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  exact ⟨hTwo ▸ (ENNReal.ofReal_le_ofReal hHalf |>.trans_eq (ENNReal.ofReal_toReal hM)),hM⟩

end NHBandPoisson

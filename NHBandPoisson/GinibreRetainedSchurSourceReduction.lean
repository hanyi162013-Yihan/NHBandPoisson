module

public import NHBandPoisson.GinibreRetainedGradeZeroError
public import NHBandPoisson.GinibreRetainedPositiveGradeIntegral

/-! The actual triangular source integral differs from its scalar
grade by at most the integrated positive-grade error. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "F" => Fin (k+1)
local notation "B" => FlagLowerEntry (k+1)

set_option maxHeartbeats 2800000 in
theorem ginibreRetainedSchurSourceReduction (x : X) (a : ℂ) (z : F → ℂ) {W : ℝ}
    (hW : 0<W) (s : ℂ) (G : (B → ℂ) → ℂ) :
    let T (t : B → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
    let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card B)
    let e (t : B → ℂ) := Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t)+
      W*ginibreRingPhysicalSchurMixedError a x (T t)))
    Integrable e → Integrable (fun t ↦ (e t:ℂ)*G t) →
    ENNReal.ofReal ‖(c:ℂ)*(∫ t, (e t:ℂ)*G t)-
      ((ginibreRingPhysicalGradeZeroIntegral a x z W).toReal:ℂ)*s‖≤
      ENNReal.ofReal c*(∫⁻ t : B → ℂ, ENNReal.ofReal (e t*‖G t-s‖)) := by
  intro T c e he hG
  have hc : 0≤c := by unfold c; positivity
  have hE (t : B → ℂ) : 0≤e t := by unfold e; positivity
  have hZ : (ginibreRingPhysicalGradeZeroIntegral a x z W).toReal=c*(∫ t, e t) := by
    unfold ginibreRingPhysicalGradeZeroIntegral
    dsimp only
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
    change c*(∫⁻ t, ENNReal.ofReal (e t)).toReal=_
    rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hE) he.aestronglyMeasurable]
  let f (t : B → ℂ) := (e t:ℂ)*G t
  let g (t : B → ℂ) := (e t:ℂ)*s
  have hI : Integrable g := (he.ofReal (𝕜:=ℂ)).mul_const s
  have hSub : (c:ℂ)*(∫ t, f t)-((ginibreRingPhysicalGradeZeroIntegral a x z W).toReal:ℂ)*s=
      (c:ℂ)*(∫ t, f t-g t) := by
    rw [hZ,Complex.ofReal_mul,integral_sub hG hI]
    unfold g
    rw [integral_mul_const,integral_complex_ofReal]
    ring
  rw [hSub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,ENNReal.ofReal_mul hc]
  refine mul_le_mul' le_rfl ?_
  have h := enorm_integral_le_lintegral_enorm (μ:=volume) (fun t ↦ f t-g t)
  rw [ofReal_norm]
  refine h.trans_eq (lintegral_congr (fun t ↦ ?_))
  rw [← ofReal_norm]
  change ENNReal.ofReal ‖f t-g t‖=_
  unfold f g
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hE t)]

end NHBandPoisson

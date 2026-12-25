module

public import NHBandPoisson.GinibreSchurGeometricRadius
public import NHBandPoisson.GinibreOutsideChartConditional

/-! Integration of the source-dependent special envelope over the upper
Schur variables leaves the frame-action weight with an explicit width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

variable {k l W m : ℕ}
local notation "F" => Fin k
local notation "I" => F ⊕ Fin m
local notation "T" => FlagLowerEntry k

theorem lintegral_ginibreRingSpecialEnvelope_source_le_frame
    (d : I ≃ Site W (l+1)) (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<W) (hk : 0<k) (hWidth : 4*(k:ℝ)/3+1≤W)
    (V : Matrix I F ℂ) (z : F → ℂ) (hOrth : Vᴴ*V=1)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) V r).det≠0)
    (hT : ∀ i, (schurFlagRingBlockMass d V i).PosDef)
    (hC : ∀ i, (schurFlagRingBlockCovariance d V i).PosDef) {qᵣ : ℝ} (hqᵣ : 0≤qᵣ) :
    let q := ginibreSchurGeometricSquaredRadius z
    let u := (W:ℝ)-(4*(k:ℝ)/3+1)
    let G := schurFlagRingFrameAction d V
    let B := ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l)*
      (1+qᵣ)^(2*ginibreRingSpecialDimension k l)
    let α (v : T → ℂ) := schurFlagRingSchurCost d V (schurFlagUpperOfSpectral z v)
    (∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G)*
      ginibreRingSpecialEnvelopeScale k l qᵣ (α v)))≤
      ENNReal.ofReal (B*Real.exp (-u*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-u*q)*G))*
        (ENNReal.ofReal Real.pi)^(Fintype.card T) := by
  intro q u G B α
  have hB : 0≤B := by unfold B ginibreRingSpecialEnvelopeBase; positivity
  have hu : 0≤u := sub_nonneg.mpr hWidth
  have hq := ginibreSchurGeometricSquaredRadius_nonneg z
  have hDet : Complex.normSq (∏ i, z i)=q^k := (ginibreSchurGeometricSquaredRadius_pow hk z).symm
  have hSource := lintegral_schurFlagRing_source_cost_le_frame d p hW V z hOrth hV hT hC hq hu hDet
  simp only [Nat.cast_add,Nat.cast_one] at hSource
  let f (v : T → ℂ) := ENNReal.ofReal (Real.exp (-(u+1)*α v-(W:ℝ)*G))
  have he (v : T → ℂ) :
      ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G)*
        ginibreRingSpecialEnvelopeScale k l qᵣ (α v))=ENNReal.ofReal B*f v := by
    unfold ginibreRingSpecialEnvelopeScale f
    change ENNReal.ofReal (Real.exp _*(B*Real.exp _))=_
    rw [← ENNReal.ofReal_mul hB, mul_left_comm (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G)) B,← Real.exp_add]
    congr 3
    unfold u
    ring
  rw [lintegral_congr he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hSource).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hB]

end NHBandPoisson

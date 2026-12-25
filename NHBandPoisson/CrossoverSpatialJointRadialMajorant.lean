module

public import NHBandPoisson.CrossoverSpatialOrdinaryRadial
public import NHBandPoisson.ProductGaussianSlices

/-! The ordinary radial majorant controls the joint measure, so it
applies to special factors that depend on the entire radial field. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

private theorem measurePi_le_of_coordinate_le {J A : Type*} [Fintype J] [MeasurableSpace A]
    {μ ν : J → Measure A} (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  have hOuter : OuterMeasure.pi (fun i => (μ i).toOuterMeasure) ≤
      OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro s _
    exact (OuterMeasure.pi_pi_le _ s).trans (Finset.prod_le_prod fun i _ => h i (s i))
  apply Measure.le_iff.mpr
  intro s hs
  simp only [Measure.pi, toMeasure_apply _ _ hs]
  exact hOuter s

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "H" => HermitianMatrixCoordinates k

/-- A polar radial coordinate with its ordinary spectral determinant and
the normalization of the width-sized Wishart measure. -/
def ginibreSpatialOrdinaryRadialMeasure (w : ℝ) (n : ℕ) (z : F → ℂ)
    (Y : J → ComplexUnitary F) (i : J) (D : Set H) : Measure M :=
  ginibreScaledWishartDensityConstant w k n •
    (((volume : Measure H).restrict D).withDensity (fun x =>
      ginibreSpatialOrdinaryRadialWeight w n z Y i (hermitianMatrixOfCoordinates x))).map
        (hermitianMatrixOfCoordinates (n := k))

set_option maxHeartbeats 3000000 in
theorem measure_pi_ginibreSpatialOrdinaryRadialMeasure_le (hL : 3 ≤ l + 1)
    (w : ℝ) (hw : 0 < w) (n : ℕ) (z : F → ℂ) (a : J → ℂ) (ε : ℝ)
    (hScale : w * (l + 1 : ℝ) * ε ^ 2 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hza : ∀ i j, ‖z j - a i‖ ≤ B)
    (Y : J → ComplexUnitary F) (D : J → Set H)
    (hD : ∀ i, MeasurableSet (D i))
    (hPos : ∀ i, ∀ x ∈ D i, (hermitianMatrixOfCoordinates x).PosDef) :
    let b := |ε| * B
    let Δ := (((b ^ 2 : ℝ) : ℂ)) • (1 : M)
    Measure.pi (fun i : J => ginibreSpatialOrdinaryRadialMeasure w n
      (fun j => (ε : ℂ) * (z j - a i)) Y i (D i)) ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) * B ^ 2)) •
        Measure.pi (fun _ : J => (ginibreScaledWishartLaw w (k + n) k).map (fun R => R - Δ)) := by
  intro b Δ
  let v (i : J) (j : F) := (ε : ℂ) * (z j - a i)
  let μ (i : J) := ginibreSpatialOrdinaryRadialMeasure w n (v i) Y i (D i)
  let c := ENNReal.ofReal (Real.exp (w * (k : ℝ) * b ^ 2))
  let p := ginibreScaledWishartLaw w (k + n) k
  let ν := p.map (fun R => R - Δ)
  let q (x : H) := hermitianMatrixOfCoordinates x
  have hq : Measurable q := (continuous_hermitianMatrixOfCoordinates k).measurable
  have hShift : Measurable (fun R : M => R - Δ) := (continuous_id.sub continuous_const).measurable
  have hb : 0 ≤ b := mul_nonneg (abs_nonneg ε) hB
  have hv (i : J) (j : F) : ‖v i j‖ ≤ b := by
    unfold v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hza i j) (abs_nonneg ε)
  have hμ (i : J) (f : M → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ R, f R ∂μ i) = ginibreScaledWishartDensityConstant w k n *
        ∫⁻ x in D i, ginibreSpatialOrdinaryRadialWeight w n (v i) Y i (q x) * f (q x) := by
    have hWeight : Measurable (fun x : H => ginibreSpatialOrdinaryRadialWeight w n (v i) Y i (q x)) := by
      unfold ginibreSpatialOrdinaryRadialWeight
      apply Measurable.ennreal_ofReal
      refine (Real.continuous_exp.measurable.comp ?_).mul ?_
      · have hTrace : Continuous (fun x : H => (q x).trace.re) := by
          simp only [Matrix.trace, Matrix.diag_apply]
          exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
            (continuous_hermitianMatrixOfCoordinates k).matrix_elem i i)
        exact measurable_const.mul hTrace.measurable
      · have hF : Continuous (fun x : H =>
            ginibreFormalOrdinaryMatrix (RingHom.id ℂ) (v i) (fun j => ginibreRingOrdinaryWeight j i) i
              (fun j => q x * (Y j).val) (fun j => (Y j).valᴴ)) := by
          apply continuous_matrix
          intro p r
          have hq' : Continuous q := continuous_hermitianMatrixOfCoordinates k
          cases p <;> cases r <;> simp only [ginibreFormalOrdinaryMatrix, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply] <;> fun_prop
        exact (hF.matrix_det.norm.pow n).measurable
    unfold μ ginibreSpatialOrdinaryRadialMeasure
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf hq]
    have hF : Measurable (fun x : H => f (q x)) := hf.comp hq
    exact congrArg (ginibreScaledWishartDensityConstant w k n * ·)
      (lintegral_withDensity_eq_lintegral_mul (volume.restrict (D i)) hWeight hF)
  have hDom (i : J) : μ i ≤ c • ν := by
    apply Measure.le_iff.mpr
    intro S hS
    let f : M → ℝ≥0∞ := S.indicator 1
    have hf : Measurable f := measurable_const.indicator hS
    rw [← lintegral_indicator_one hS, hμ i f hf, Measure.smul_apply, smul_eq_mul]
    change _ ≤ c * ν S
    rw [← lintegral_indicator_one hS (μ := ν)]
    unfold ν
    rw [lintegral_map hf hShift]
    exact lintegral_ginibreSpatialOrdinaryRadialWeight_le_shiftedWishart hL w hw n (v i) Y i hb (hv i)
      (hD i) (hPos i) f hf
  let _ : IsProbabilityMeasure p := by
    unfold p ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul w⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).mpr inferInstance
  refine (measurePi_le_of_coordinate_le hDom).trans_eq ?_
  change Measure.pi (fun _ : J => c • ν) = ENNReal.ofReal (Real.exp ((k : ℝ) * B ^ 2)) • Measure.pi (fun _ => ν)
  rw [pi_smul_finite_measures _ _ (fun _ => ENNReal.ofReal_ne_top), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hC : c ^ (l + 1) = ENNReal.ofReal (Real.exp ((k : ℝ) * B ^ 2)) := by
    unfold c b
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_pow, sq_abs, Nat.cast_succ]
    rw [show (l + 1 : ℝ) * (w * (k : ℝ) * (ε ^ 2 * B ^ 2)) =
      (w * (l + 1 : ℝ) * ε ^ 2) * ((k : ℝ) * B ^ 2) by ring, hScale, one_mul]
  rw [hC]

end NHBandPoisson

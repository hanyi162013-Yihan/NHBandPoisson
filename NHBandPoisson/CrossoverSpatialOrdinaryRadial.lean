module

public import NHBandPoisson.GinibreRadialAngularSuppression
public import NHBandPoisson.GinibreScaledWishartDensity

/-! Ordinary factors of the spatially shifted ring are dominated by a
common real Wishart translation. The estimate applies on defect sets. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "H" => HermitianMatrixCoordinates k
local notation "J" => Fin (l + 1)

def ginibreSpatialOrdinaryRadialWeight (w : ℝ) (n : ℕ) (z : F → ℂ)
    (Y : J → ComplexUnitary F) (i : J) (A : M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-w * A.trace.re) *
    ‖(ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ ginibreRingOrdinaryWeight j i) i
      (fun j ↦ A * (Y j).val) (fun j ↦ (Y j).valᴴ)).det‖ ^ n)

set_option maxHeartbeats 2800000 in
theorem lintegral_ginibreSpatialOrdinaryRadialWeight_le_shiftedWishart
    (hL : 3 ≤ l + 1) (w : ℝ) (hw : 0 < w) (n : ℕ) (z : F → ℂ)
    (Y : J → ComplexUnitary F) (i : J) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ j, ‖z j‖ ≤ b)
    {D : Set H} (hD : MeasurableSet D) (hPos : ∀ x ∈ D, (hermitianMatrixOfCoordinates x).PosDef)
    (f : M → ℝ≥0∞) (hf : Measurable f) :
    let Δ := (((b ^ 2 : ℝ) : ℂ)) • (1 : M)
    ginibreScaledWishartDensityConstant w k n *
      (∫⁻ x in D, ginibreSpatialOrdinaryRadialWeight w n z Y i (hermitianMatrixOfCoordinates x) *
        f (hermitianMatrixOfCoordinates x)) ≤
      ENNReal.ofReal (Real.exp (w * (k : ℝ) * b ^ 2)) *
        ∫⁻ R, f (R - Δ) ∂ginibreScaledWishartLaw w (k + n) k := by
  intro Δ
  let A (x : H) : M := hermitianMatrixOfCoordinates x
  let d := hermitianMatrixReadout Δ
  let c := ENNReal.ofReal (Real.exp (w * (k : ℝ) * b ^ 2))
  let F₀ (R : M) := f (R - Δ)
  let g (x : H) := ginibreScaledWishartWeight w n x * F₀ (A x)
  let P (x : H) := ginibreSpatialOrdinaryRadialWeight w n z Y i (A x) * f (A x)
  have hΔ : Δ.PosSemidef := Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg b, rfl⟩)
  have hA (x : H) : A (x + d) = A x + Δ := by
    have h := (hermitianMatrixOfCoordinatesLinear k).map_add x d
    change A (x + d) = A x + A d at h
    rwa [show A d = Δ from hermitianMatrixOfCoordinates_readout _ hΔ.isHermitian] at h
  have hF₀ : Measurable F₀ := hf.comp (continuous_id.sub continuous_const).measurable
  have hg : Measurable g := (measurable_ginibreScaledWishartWeight w k n).mul
    (hF₀.comp (continuous_hermitianMatrixOfCoordinates k).measurable)
  have hV : MeasurePreserving (fun x : H ↦ x + d) volume volume :=
    (measurePreserving_add_right (volume : Measure (Fin k → ℝ)) d.1).prod
      (measurePreserving_add_right (volume : Measure (FlagLowerEntry k → ℂ)) d.2)
  have hShiftTrace : Δ.trace.re = (k : ℝ) * b ^ 2 := by
    unfold Δ
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    change (Complex.ofReal (b ^ 2) * Complex.ofReal (k : ℝ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hMajorize (x : H) (hx : x ∈ D) : P x ≤ c * g (x + d) := by
    have hX := hPos x hx
    have ht : (A (x + d)).PosDef := by rw [hA]; exact hX.add_posSemidef hΔ
    have hDet₀ := norm_det_ginibreRingOrdinary_redistributed_le hL z (fun _ : J ↦ A x) Y i
      hX.posSemidef hb hz
    have hLoss : 0 ≤ (1 - Real.exp (-ginibreRingAngularGap Y i / 18)) * (A x).det.re := by
      apply mul_nonneg
      · have h := (ginibreRingAngularGap_range Y i).1
        have he : Real.exp (-ginibreRingAngularGap Y i / 18) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by norm_num))
        exact sub_nonneg.mpr he
      · exact (Complex.nonneg_iff.mp hX.posSemidef.det_nonneg).1
    have hDet := hDet₀.trans (sub_le_self _ hLoss)
    have hExp : Real.exp (-w * (A x).trace.re) =
        Real.exp (w * (k : ℝ) * b ^ 2) * Real.exp (-w * (A (x + d)).trace.re) := by
      rw [← Real.exp_add, hA, Matrix.trace_add, Complex.add_re, hShiftTrace]
      congr 1
      ring
    have hExpDet : ginibreSpatialOrdinaryRadialWeight w n z Y i (A x) ≤
        c * ginibreScaledWishartWeight w n (x + d) := by
      unfold ginibreSpatialOrdinaryRadialWeight ginibreScaledWishartWeight
      rw [ite_eq_left ht, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      change Real.exp (-w * (A x).trace.re) * _ ≤
        Real.exp (w * (k : ℝ) * b ^ 2) * (Real.exp (-w * (A (x + d)).trace.re) * (A (x + d)).det.re ^ n)
      rw [hExp, hA, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDet n) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    have hfEq : F₀ (A (x + d)) = f (A x) := by
      unfold F₀
      rw [hA, add_sub_cancel_right]
    unfold P g
    rw [hfEq, ← mul_assoc]
    exact mul_le_mul' hExpDet le_rfl
  have hInt : (∫⁻ x in D, P x) ≤ c * ∫⁻ x, g x := by
    rw [← lintegral_indicator hD]
    calc
      _ ≤ ∫⁻ x : H, c * g (x + d) := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ D
        · rw [indicator_of_mem hx]
          exact hMajorize x hx
        · rw [indicator_of_notMem hx]
          exact zero_le
      _ = _ := by
        have hg' : Measurable (fun x : H ↦ g (x + d)) := hg.comp hV.measurable
        rw [lintegral_const_mul _ hg', ← lintegral_map hg hV.measurable, hV.map_eq]
  rw [lintegral_ginibreScaledWishartLaw_eq_density w hw k n hF₀]
  change ginibreScaledWishartDensityConstant w k n * (∫⁻ x in D, P x) ≤
    c * (ginibreScaledWishartDensityConstant w k n * ∫⁻ x, g x)
  rw [mul_left_comm c]
  exact mul_le_mul' le_rfl hInt

set_option maxHeartbeats 2200000 in
theorem prod_lintegral_ginibreSpatialOrdinaryRadialWeight_le_shiftedWishart
    (hL : 3 ≤ l + 1) (w : ℝ) (hw : 0 < w) (n : ℕ) (z : F → ℂ) (a : J → ℂ)
    (ε : ℝ) (hScale : w * (l + 1 : ℝ) * ε ^ 2 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hza : ∀ i j, ‖z j - a i‖ ≤ B)
    (Y : J → ComplexUnitary F) (s : Finset J) (D : J → Set H)
    (hD : ∀ i ∈ s, MeasurableSet (D i))
    (hPos : ∀ i ∈ s, ∀ x ∈ D i, (hermitianMatrixOfCoordinates x).PosDef)
    (f : J → M → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    let b := |ε| * B
    let Δ := (((b ^ 2 : ℝ) : ℂ)) • (1 : M)
    (∏ i ∈ s, ginibreScaledWishartDensityConstant w k n *
      ∫⁻ x in D i, ginibreSpatialOrdinaryRadialWeight w n (fun j ↦ (ε : ℂ) * (z j - a i)) Y i
        (hermitianMatrixOfCoordinates x) * f i (hermitianMatrixOfCoordinates x)) ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) * B ^ 2)) *
        ∏ i ∈ s, ∫⁻ R, f i (R - Δ) ∂ginibreScaledWishartLaw w (k + n) k := by
  intro b Δ
  have hb : 0 ≤ b := mul_nonneg (abs_nonneg ε) hB
  have hz (i : J) (j : F) : ‖(ε : ℂ) * (z j - a i)‖ ≤ b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hza i j) (abs_nonneg _)
  let g (i : J) := ∫⁻ R, f i (R - Δ) ∂ginibreScaledWishartLaw w (k + n) k
  have hSite (i : J) (hi : i ∈ s) := lintegral_ginibreSpatialOrdinaryRadialWeight_le_shiftedWishart
    hL w hw n (fun j ↦ (ε : ℂ) * (z j - a i)) Y i hb (hz i) (hD i hi) (hPos i hi) (f i) (hf i hi)
  refine (Finset.prod_le_prod hSite).trans ?_
  change (∏ i ∈ s, ENNReal.ofReal (Real.exp (w * (k : ℝ) * b ^ 2)) * g i) ≤
    ENNReal.ofReal (Real.exp ((k : ℝ) * B ^ 2)) * ∏ i ∈ s, g i
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
  have hCard : (s.card : ℝ) ≤ (l + 1 : ℝ) := by
    have h := Finset.card_le_univ s
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  calc
    (s.card : ℝ) * (w * (k : ℝ) * b ^ 2) ≤ (l + 1 : ℝ) * (w * (k : ℝ) * b ^ 2) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = (w * (l + 1 : ℝ) * ε ^ 2) * ((k : ℝ) * B ^ 2) := by
      unfold b
      rw [mul_pow, sq_abs]
      ring
    _ = _ := by rw [hScale, one_mul]

end NHBandPoisson

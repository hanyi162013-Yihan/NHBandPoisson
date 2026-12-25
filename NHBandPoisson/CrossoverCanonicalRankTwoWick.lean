module

public import NHBandPoisson.CrossoverSchurPinBulkTranslation
public import NHBandPoisson.GinibreCanonicalShiftedSchurIntegral

/-! Exact Wick formula for the canonical shifted Schur integral occurring
in the physical integrand, with its Gram amplitude, moving radial shift,
Fourier normalization and physical Schur coordinate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ComplexOrder

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))
local notation "B" => FlagLowerEntry 2

private abbrev rankTwoSingleEntry : Unique B :=
  ⟨⟨⟨0,1,by decide⟩⟩, by decide⟩

private theorem rankTwoSchurIntegral_one_coordinate (f : (B → ℂ) → ℂ) :
    (∫ t, f t) = ∫ u : ℂ, f (fun _ ↦ u) := by
  let : Unique B := rankTwoSingleEntry
  let e := (MeasurableEquiv.piUnique (fun _ : B ↦ ℂ)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piUnique (fun _ : B ↦ ℂ)).symm (MeasurableEquiv.piUnique _)
  exact (he.integral_comp e.measurableEmbedding f).symm

private theorem rankTwoSchurUpper_const (z : F → ℂ) (u : ℂ) :
    schurFlagUpperOfSpectral z (fun _ ↦ u) = !![z 0,u;0,z 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact schurFlagUpperOfSpectral_diag _ _ _
  · exact schurFlagUpperOfSpectral_strict _ _ ⟨0,1,by decide⟩
  · exact schurFlagUpperOfSpectral_isUpperTriangular _ _ (by decide : (0:F) < 1)
  · exact schurFlagUpperOfSpectral_diag _ _ _

private theorem rankTwoSchurUpper_add_scalar (s : ℂ) (z : F → ℂ) (u : ℂ) :
    s • (1:M)+schurFlagUpperOfSpectral (fun i ↦ z i-s) (fun _ ↦ u) = !![z 0,u;0,z 1] := by
  rw [rankTwoSchurUpper_const]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,smul_eq_mul]

private theorem rankTwoSchurUpper_affine (z : F → ℂ) (u : ℂ) :
    !![z 0,u;0,z 1] = Matrix.diagonal z + u • (!![0,1;0,0]:M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]

/-- In physical Schur coordinates the precision is W times a sum over
sites. The scalar trace compensation is constant on each upper-pin
fiber, including for diagonal marks with nonzero microscopic trace. -/
theorem exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision {l : ℕ} (x : U[l]) :
    ∃ (P : ℝ) (α β : ℂ), 0 < P ∧ P = ginibreRingPhysicalSchurCost x (!![0,1;0,0]:M) ∧ ∀ {W : ℝ}, 0 < W → ∀ (s : ℂ) (z : F → ℂ),
      let d := α*z 1-β*z 0
      let w := fun u : ℂ ↦ ginibreRingPhysicalSchurTriangularWeight x s z W (fun _ ↦ u)
      ∀ f : ℂ → ℂ, (∫ u : ℂ, w u • f u) =
        ((Real.pi/(W*P))*w (-d)) • ∫ v, f (v-d) ∂circularGaussian (Real.toNNReal ((2*(W*P))⁻¹)) := by
  let G := ginibreFrameSiteMass (ginibreFramePhysicalPrefix x)
  have hG (i : J[l]) : (G i).PosDef := Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (ginibreFramePhysicalPrefix_isUnit_det x i)))
  have hCost (A : M) : ginibreRingPhysicalSchurCost x A = ginibreSchurMassCost G A := by
    simp only [ginibreRingPhysicalSchurCost,ginibreSchurFrameCost,ginibreSchurFramePairing,
      ginibreSchurMassCost,Complex.re_sum,frameMassThreePointAverage,ginibreFrameSmoothedMass,G]
  obtain ⟨P,α,β,hP,hform⟩ := exists_ginibreSchurMassCost_rankTwo_gaussian G hG
  have h0 : (!![0,0;0,0]:M) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hprec := (hform 0 0).1 (1:ℂ)
  dsimp only at hprec
  rw [mul_zero,mul_zero,sub_zero,neg_zero,h0,add_zero,Complex.normSq_one,mul_one,
    show ginibreSchurMassCost G 0 = 0 by simp [ginibreSchurMassCost],zero_add] at hprec
  refine ⟨P,α,β,hP,hprec.symm.trans (hCost _).symm,?_⟩
  intro W hW s z d w f
  let E (u : ℂ) := W*(ginibreSchurMassCost G !![z 0,u;0,z 1]-‖s‖^2*ginibreRingPhysicalSchurCost x 1-
    2*((((l+1:ℕ):ℂ))*s*star ((z 0-s)+(z 1-s))).re)
  have hw (u : ℂ) : w u = Real.exp (-E u) := by
    dsimp only [w,ginibreRingPhysicalSchurTriangularWeight,ginibreRingPhysicalSchurMixedError,E]
    rw [rankTwoSchurUpper_add_scalar,hCost !![z 0,u;0,z 1],rankTwoSchurUpper_const]
    rw [show (!![z 0-s,u;0,z 1-s]:M).trace = (z 0-s)+(z 1-s) from Matrix.trace_fin_two _]
    congr 1
    ring
  have hsq (u : ℂ) : E u = E (-d) + (W*P)*Complex.normSq (u+d) := by
    dsimp only [E]
    have h := (hform (z 0) (z 1)).1 u
    change ginibreSchurMassCost G !![z 0,u;0,z 1] =
      ginibreSchurMassCost G !![z 0,-d;0,z 1] + P*Complex.normSq (u+d) at h
    rw [h]
    ring
  have hwp := mul_pos hW hP
  have hσ : Real.toNNReal ((2*(W*P))⁻¹) = ⟨(2*(W*P))⁻¹,by positivity⟩ := by
    ext
    exact Real.coe_toNNReal _ (by positivity)
  simp_rw [hw,hσ]
  exact integral_schurPin_gaussian_of_square hwp _ _ _ hsq f

theorem exists_rankTwoPhysicalSchurTriangular_gaussian {l : ℕ} (x : U[l]) :
    ∃ (P : ℝ) (α β : ℂ), 0 < P ∧ ∀ {W : ℝ}, 0 < W → ∀ (s : ℂ) (z : F → ℂ),
      let d := α*z 1-β*z 0
      let w := fun u : ℂ ↦ ginibreRingPhysicalSchurTriangularWeight x s z W (fun _ ↦ u)
      ∀ f : ℂ → ℂ, (∫ u : ℂ, w u • f u) =
        ((Real.pi/(W*P))*w (-d)) • ∫ v, f (v-d) ∂circularGaussian (Real.toNNReal ((2*(W*P))⁻¹)) := by
  obtain ⟨P,α,β,hP,_,hh⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  exact ⟨P,α,β,hP,hh⟩

/-- The canonical two-point integrand after integrating its Schur
coordinate is a finite diagonal Wick sum. All radial and angular
arguments agree with the canonical correlation integrand. -/
theorem exists_ginibreCanonicalShiftedSchurIntegral_rankTwo_wick_with_precision {l : ℕ} (x : U[l]) :
    ∃ (P : ℝ) (α β : ℂ), 0 < P ∧ P = ginibreRingPhysicalSchurCost x (!![0,1;0,0]:M) ∧ ∀ {W : ℝ}, 0 < W → ∀ (s : ℂ) (z : F → ℂ)
      (r : J[l] → M) (Y : J[l] → ComplexUnitary F),
      let d := α*z 1-β*z 0
      let G := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
      let X := fun i ↦ r i-ginibreRingRadialShift z Y i
      let H : M := !![0,1;0,0]
      let D := crossoverSchurPinSpecialPolynomial z (Matrix.diagonal z-d • H) H
        (ginibreGramBlockAmplitude G) (ginibreGramBlockComplement G) X Y
      let Δ := (ginibreTangentFourierDeterminant l (‖s‖^2):ℂ)^4
      ginibreCanonicalShiftedSchurIntegral s z W x r Y =
        (((l+1:ℝ)/P) * ginibreRingPhysicalSchurTriangularWeight x s z W (fun _ ↦ -d)) •
          (crossoverSchurPinWickSum (Real.toNNReal ((2*(W*P))⁻¹)) D / Δ) := by
  obtain ⟨P,α,β,hP,hEq,he⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  refine ⟨P,α,β,hP,hEq,?_⟩
  intro W hW s z r Y d G X H D Δ
  let w := fun u : ℂ ↦ ginibreRingPhysicalSchurTriangularWeight x s z W (fun _ ↦ u)
  let S (u : ℂ) := ginibreRingSpecialRadialFactor z (Matrix.diagonal z+u • H)
    (ginibreGramBlockAmplitude G) (ginibreGramBlockComplement G) X Y
  have hv (v : ℂ) : S (v-d) = crossoverSchurPinPolynomialValue D v := by
    dsimp only [S,D]
    rw [crossoverSchurPinSpecialPolynomial_eval,sub_smul]
    congr 1
    abel
  have hf := he hW s z (fun u ↦ S u/Δ)
  change (∫ u, w u • (S u/Δ)) = ((Real.pi/(W*P))*w (-d)) •
    (∫ v, S (v-d)/Δ ∂circularGaussian (Real.toNNReal ((2*(W*P))⁻¹))) at hf
  simp_rw [hv,integral_div,integral_crossoverSchurPinPolynomialValue] at hf
  have hcard : Fintype.card B = 1 := by decide
  let f (t : B → ℂ) := (ginibreRingPhysicalSchurTriangularWeight x s z W t:ℂ)*
    (ginibreRingSpecialRadialFactor z (s • (1:M)+schurFlagUpperOfSpectral (fun i ↦ z i-s) t)
      (ginibreGramBlockAmplitude G) (ginibreGramBlockComplement G) X Y/Δ)
  change ((((l+1:ℝ)*W/Real.pi)^Fintype.card B:ℝ):ℂ)*(∫ t, f t) = _
  rw [rankTwoSchurIntegral_one_coordinate f,hcard,pow_one]
  dsimp only [f]
  simp_rw [rankTwoSchurUpper_add_scalar,rankTwoSchurUpper_affine]
  change (((l+1:ℝ)*W/Real.pi:ℝ):ℂ)*(∫ u : ℂ, ((w u:ℝ):ℂ)*(S u/Δ)) = _
  change (((l+1:ℝ)*W/Real.pi):ℝ) • (∫ u : ℂ, w u • (S u/Δ)) = _
  rw [hf,smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero,hW.ne',hP.ne']
  rfl

theorem exists_ginibreCanonicalShiftedSchurIntegral_rankTwo_wick {l : ℕ} (x : U[l]) :
    ∃ (P : ℝ) (α β : ℂ), 0 < P ∧ ∀ {W : ℝ}, 0 < W → ∀ (s : ℂ) (z : F → ℂ)
      (r : J[l] → M) (Y : J[l] → ComplexUnitary F),
      let d := α*z 1-β*z 0
      let G := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
      let X := fun i ↦ r i-ginibreRingRadialShift z Y i
      let H : M := !![0,1;0,0]
      let D := crossoverSchurPinSpecialPolynomial z (Matrix.diagonal z-d • H) H
        (ginibreGramBlockAmplitude G) (ginibreGramBlockComplement G) X Y
      let Δ := (ginibreTangentFourierDeterminant l (‖s‖^2):ℂ)^4
      ginibreCanonicalShiftedSchurIntegral s z W x r Y =
        (((l+1:ℝ)/P) * ginibreRingPhysicalSchurTriangularWeight x s z W (fun _ ↦ -d)) •
          (crossoverSchurPinWickSum (Real.toNNReal ((2*(W*P))⁻¹)) D / Δ) := by
  obtain ⟨P,α,β,hP,_,h⟩ := exists_ginibreCanonicalShiftedSchurIntegral_rankTwo_wick_with_precision x
  exact ⟨P,α,β,hP,h⟩

end NHBandPoisson

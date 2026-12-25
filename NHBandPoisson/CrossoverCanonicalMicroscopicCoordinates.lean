module

public import NHBandPoisson.CrossoverCanonicalSchurEnergyTail
public import NHBandPoisson.CrossoverSourcePositiveShiftedEnvelope
public import NHBandPoisson.ComplexCoordinateScaling
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The exact physical Schur integral in microscopic coordinates.
The change of variables removes the length-width Gaussian prefactor
and exposes the translated positive-frame likelihood. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "B" => FlagLowerEntry (k+1)
local notation "T" => (B→ℂ)
local notation "J" => Fin (l+1)
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→M)
local notation "Y" => (J→ComplexUnitary F)

theorem schurFlagUpperOfSpectral_scale (s : ℂ) (d : F→ℂ) (u : T) :
    schurFlagUpperOfSpectral (fun i ↦ s*d i) (s • u)=s • schurFlagUpperOfSpectral d u := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · change schurFlagUpperOfSpectral (fun i ↦ s*d i) (s • u) i j=
      s*schurFlagUpperOfSpectral d u i j
    exact (schurFlagUpperOfSpectral_strict _ _ ⟨i,j,h⟩).trans
      (congrArg (s*·) (schurFlagUpperOfSpectral_strict d u ⟨i,j,h⟩)).symm
  · simp [Matrix.smul_apply,smul_eq_mul]
  · simp only [(schurFlagUpperOfSpectral_isUpperTriangular _ _) h,Matrix.smul_apply,smul_zero]

theorem ginibreRingPhysicalSchurTriangularWeight_micro_trace_zero
    (x : X) (a : ℂ) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0) (W : ℝ) (u : T) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let A := schurFlagUpperOfSpectral d u
    ginibreRingPhysicalSchurTriangularWeight x a z W ((σ:ℂ) • u)=
      Real.exp (crossoverSourcePositiveShiftedExponent W a A x) := by
  intro σ z A
  have hZ : (fun i ↦ z i-a)=fun i ↦ (σ:ℂ)*d i := by
    funext i
    unfold z
    ring
  have hTr : A.trace=0 := by
    simpa only [A,Matrix.trace,Matrix.diag_apply,schurFlagUpperOfSpectral_diag,Matrix.diagonal_apply_eq] using hd
  unfold ginibreRingPhysicalSchurTriangularWeight
  rw [hZ,schurFlagUpperOfSpectral_scale]
  unfold crossoverSourcePositiveShiftedExponent
  rw [show W*(l+1:ℝ)=(l+1:ℝ)*W by ring]
  unfold ginibreRingPhysicalSchurMixedError
  simp only [show (schurFlagUpperOfSpectral d u).trace=0 from hTr,Matrix.trace_smul,
    smul_zero,star_zero,mul_zero,Complex.zero_re,add_zero]
  apply congrArg Real.exp
  change -(W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • A)+W*
    (ginibreRingPhysicalSchurCost x (a • 1+(σ:ℂ) • A)-
      (‖a‖^2*ginibreRingPhysicalSchurCost x 1+ginibreRingPhysicalSchurCost x ((σ:ℂ) • A))))=
    -W*(ginibreRingPhysicalSchurCost x (a • 1+(σ:ℂ) • A)-‖a‖^2*ginibreRingPhysicalSchurCost x 1)
  ring

set_option maxHeartbeats 3500000 in
theorem ginibreCanonicalShiftedSchurIntegral_eq_microscopic
    (a : ℂ) (d : F→ℂ) {W : ℝ} (hW : 0<W) (x : X) (r : R) (y : Y) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    ginibreCanonicalShiftedSchurIntegral a z W x r y=
      ((Real.pi:ℂ)⁻¹)^Fintype.card B*
        ∫ u : T, ginibreCanonicalShiftedSchurIntegrand a z W x r y ((σ:ℂ) • u) := by
  intro σ z
  let N := (l+1:ℝ)*W
  let s := Real.sqrt N
  have hN : 0<N := mul_pos (by positivity) hW
  have hs := Real.sqrt_pos.mpr hN
  have hDim : Module.finrank ℝ T=2*Fintype.card B := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,Nat.mul_comm]
  let f := ginibreCanonicalShiftedSchurIntegrand a z W x r y
  have hScale := Measure.integral_comp_inv_smul_of_nonneg (volume:Measure T) f hs.le
  rw [hDim,pow_mul,Real.sq_sqrt hN.le] at hScale
  change (∫ u : T,f ((σ:ℂ) • u))=N^Fintype.card B • (∫ u,f u) at hScale
  change (((N/Real.pi)^Fintype.card B:ℝ):ℂ)*(∫ u,f u)=
    ((Real.pi:ℂ)⁻¹)^Fintype.card B*(∫ u,f ((σ:ℂ) • u))
  rw [hScale,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_div,div_pow,
    div_eq_mul_inv,inv_pow]
  ring

theorem ginibreCanonicalShiftedSchurIntegrand_eq_microscopic_source
    (a : ℂ) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (W : ℝ) (x : X) (r : R) (y : Y) (u : T) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let B₀ := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B₀
    let U := ginibreGramBlockComplement B₀
    let S (i : J) := r i-ginibreRingRadialShift z y i
    let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F×F))

    ginibreCanonicalShiftedSchurIntegrand a z W x r y ((σ:ℂ) • u)=
      (Real.exp (crossoverSourcePositiveShiftedExponent W a (schurFlagUpperOfSpectral d u) x):ℂ)*
      (ginibreRingSpecialRadialFactor z (a • (1:M)+(σ:ℂ) • schurFlagUpperOfSpectral d u)
        Q U S y/Δ) := by
  intro σ z B₀ Q U S Δ
  have hZ : (fun i ↦ z i-a)=fun i ↦ (σ:ℂ)*d i := by funext i; unfold z; ring
  let f (A : M) := ginibreRingSpecialRadialFactor z A Q U S y/Δ
  have hw := ginibreRingPhysicalSchurTriangularWeight_micro_trace_zero x a d hd W u
  change ginibreRingPhysicalSchurTriangularWeight x a z W ((σ:ℂ) • u)=_ at hw
  change ((ginibreRingPhysicalSchurTriangularWeight x a z W ((σ:ℂ) • u)):ℂ)*
    f (a • 1+schurFlagUpperOfSpectral (fun i ↦ z i-a) ((σ:ℂ) • u))=
      (Real.exp (crossoverSourcePositiveShiftedExponent W a (schurFlagUpperOfSpectral d u) x):ℂ)*
        f (a • 1+(σ:ℂ) • schurFlagUpperOfSpectral d u)
  rw [hw,hZ,schurFlagUpperOfSpectral_scale]

theorem ginibreCanonicalShiftedSchurIntegral_eq_microscopic_source
    (a : ℂ) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {W : ℝ} (hW : 0<W) (x : X) (r : R) (y : Y) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let B₀ := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B₀
    let U := ginibreGramBlockComplement B₀
    let S (i : J) := r i-ginibreRingRadialShift z y i
    let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F×F))
    ginibreCanonicalShiftedSchurIntegral a z W x r y=
      ((Real.pi:ℂ)⁻¹)^Fintype.card B*
        ∫ u : T,
          (Real.exp (crossoverSourcePositiveShiftedExponent W a (schurFlagUpperOfSpectral d u) x):ℂ)*
          (ginibreRingSpecialRadialFactor z (a • (1:M)+(σ:ℂ) • schurFlagUpperOfSpectral d u)
            Q U S y/Δ) := by
  intro σ z B₀ Q U S Δ
  rw [ginibreCanonicalShiftedSchurIntegral_eq_microscopic a d hW x r y]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  exact ginibreCanonicalShiftedSchurIntegrand_eq_microscopic_source a d hd W x r y u

end NHBandPoisson

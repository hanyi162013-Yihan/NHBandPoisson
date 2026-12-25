module

public import NHBandPoisson.GinibreGramRadialIntegrability
public import NHBandPoisson.GinibrePhysicalGramSimplexAlignment
public import NHBandPoisson.GinibrePhysicalSchurWeight

/-! The actual normalized special determinant with its Schur weight,
measurable jointly in the frame, radial, angular and pin variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→M)
local notation "U" => (J→G)
local notation "T" => (FlagLowerEntry (k+1)→ℂ)

def ginibreCanonicalShiftedSchurIntegrand (a : ℂ) (z : F→ℂ) (W : ℝ) (x : X) (r : R) (Y : U) (t : T) : ℂ :=
  let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let Q := ginibreGramBlockAmplitude B
  let Qperp := ginibreGramBlockComplement B
  let r' (i : J) := r i-ginibreRingRadialShift z Y i
  let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F×F))
  let A (t : T) := a • (1:M)+schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  (ginibreRingPhysicalSchurTriangularWeight x a z W t:ℂ)*
    (ginibreRingSpecialRadialFactor z (A t) Q Qperp r' Y/Δ)

set_option maxHeartbeats 6000000 in
theorem measurable_ginibreCanonicalShiftedSchurIntegrand (a : ℂ) (z : F→ℂ) (W : ℝ) :
    Measurable (fun p : (X×R×U)×T ↦
      ginibreCanonicalShiftedSchurIntegrand a z W p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let Ω := X×R×U
  let S := Ω×T
  let A₁ (t : T) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  let A (s : S) := a • (1:M)+A₁ s.2
  let Y (s : S) := s.1.2.2
  let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let r (s : S) (i : J) := s.1.2.1 i-ginibreRingRadialShift z (Y s) i
  let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F×F))
  have hA₁ : Measurable A₁ := continuous_schurFlagUpperOfSpectral.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hA : Measurable A := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun s : S ↦ (a • (1:M)) i j+A₁ s.2 i j)
    exact measurable_const.add ((hA₁.comp measurable_snd).eval_matrix (i:=i) (j:=j))
  have hY : Measurable Y := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hR : Measurable r := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.of_eval_matrix
    intro u v
    exact (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_fst : Measurable (Prod.fst : S→Ω))))).eval_matrix (i:=u) (j:=v)).sub
        (((measurable_ginibreRingRadialShift z i).comp hY).eval_matrix (i:=u) (j:=v))
  have hB : Measurable B := by
    apply measurable_ginibreNormalizeSchurMassField.comp
    apply measurable_pi_iff.mpr
    intro i
    simp_rw [ginibreFrameClosedAnchoredReadout_gram]
    have hP := measurable_ginibreFrameActualTangentPrefix_val (k:=k+1) (n:=l) i
    exact ginibreMeasurable_matrix_mul hP (continuous_id.matrix_conjTranspose.measurable.comp hP)
  have hB' : Measurable (fun s : S ↦ B s.1.1) := hB.comp (measurable_fst.comp measurable_fst)
  have hG := measurable_ginibreRingRedistributedIntegrand_of_measurable z hA
    (measurable_ginibreGramBlockAmplitude.comp hB') (measurable_ginibreGramBlockComplement.comp hB') hR hY 0
  have hSpecial : Measurable fun s : S ↦ ginibreRingSpecialRadialFactor z (A s)
      (ginibreGramBlockAmplitude (B s.1.1)) (ginibreGramBlockComplement (B s.1.1)) (r s) (Y s) := by
    simpa only [ginibreRingRedistributedIntegrand,ginibreFormalFactoredDeterminant,pow_zero,
      Finset.prod_const_one,mul_one,ginibreRingSpecialRadialFactor,Function.comp_apply] using hG
  have hPair : Measurable (fun s : S ↦ (s.1.1,A₁ s.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (hA₁.comp measurable_snd)
  have he : Measurable (fun s : S ↦ ginibreRingPhysicalSchurTriangularWeight s.1.1 a z W s.2) :=
    Real.measurable_exp.comp
      ((((measurable_ginibreRingPhysicalSchurCost (k:=k) (l:=l)).comp hPair |>.const_mul W).add
        ((measurable_ginibreRingPhysicalSchurMixedError (k:=k) (l:=l) a).comp hPair |>.const_mul W)).neg)
  exact (Complex.measurable_ofReal.comp he).mul (hSpecial.div_const Δ)

def ginibreCanonicalShiftedSchurIntegral (a : ℂ) (z : F→ℂ) (W : ℝ) (x : X) (r : R) (Y : U) : ℂ :=
  let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
  (c:ℂ)*(∫ t : T,ginibreCanonicalShiftedSchurIntegrand a z W x r Y t)

set_option maxHeartbeats 1200000 in
theorem measurable_ginibreCanonicalShiftedSchurIntegral (a : ℂ) (z : F→ℂ) (W : ℝ) :
    Measurable (fun p : X×R×U ↦ ginibreCanonicalShiftedSchurIntegral a z W p.1 p.2.1 p.2.2) := by
  have h := measurable_ginibreCanonicalShiftedSchurIntegrand (k:=k) (l:=l) a z W
  exact h.stronglyMeasurable.integral_prod_right'.measurable.const_mul _

end NHBandPoisson

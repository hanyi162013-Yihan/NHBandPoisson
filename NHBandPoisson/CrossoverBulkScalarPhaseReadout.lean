module

public import NHBandPoisson.CrossoverBulkScalarWindingReadout
public import NHBandPoisson.CrossoverSourceCompactWindingWeighted

/-! The angular winding phase has unit modulus on the whole decoded
chart. Restoring it preserves the scalar-factor error. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "V" => (J×(F×F)→ℝ)
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem norm_exp_crossoverBulkScalarAngularPhase (anchor : G) (Z : V) :
    ‖Complex.exp (crossoverBulkScalarAngularPhase anchor Z)‖=1 := by
  rw [Complex.norm_exp]
  have hTrace (i : J) : ((crossoverCenterPhysicalAngularLog anchor Z i).trace).im=0 :=
    ginibreHermitian_trace_im_eq_zero _ (isHermitian_crossoverCenterPhysicalAngularLog anchor Z i)
  have hSum : (∑ i,(crossoverCenterPhysicalAngularLog anchor Z i).trace).im=0 := by
    simp only [Complex.im_sum,hTrace,Finset.sum_const_zero]
  have hRe : (crossoverBulkScalarAngularPhase anchor Z).re=0 := by
    unfold crossoverBulkScalarAngularPhase
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      neg_zero,mul_zero,sub_zero,hSum]
    have h : (((k+1:ℂ)/2).im)=0 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_add,
        ← Complex.ofReal_div,Complex.ofReal_im]
    simp only [h,zero_mul,sub_zero]
  rw [hRe,Real.exp_zero]

theorem exp_crossoverBulkScalarAngularPhase_eq_flatPhase (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (anchor : G) (Z : V) :
    Complex.exp (crossoverBulkScalarAngularPhase anchor Z)=crossoverSourceCompactFlatPhase a Z := by
  unfold crossoverBulkScalarAngularPhase crossoverSourceCompactFlatPhase
  rw [ginibreFlatAngularTraceCoefficient_eq_half (k+1) a hG]
  simp only [trace_crossoverCenterPhysicalAngularLog]
  have hRe (i : J) : (((ginibreCyclicCoordinateMatrix Z i).trace.re:ℝ):ℂ)=
      (ginibreCyclicCoordinateMatrix Z i).trace := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      exact (ginibreHermitian_trace_im_eq_zero _ (isHermitian_ginibreCyclicCoordinateMatrix Z i)).symm
  simp only [hRe,Nat.cast_add,Nat.cast_one]

theorem norm_crossoverBulkScalarAngularPhase_mul_sub
    (anchor : G) (Z : V) (f c : ℂ) :
    ‖Complex.exp (crossoverBulkScalarAngularPhase anchor Z)*f-
      Complex.exp (crossoverBulkScalarAngularPhase anchor Z)*c‖=‖f-c‖ := by
  rw [← mul_sub,norm_mul,norm_exp_crossoverBulkScalarAngularPhase,one_mul]

theorem crossoverBulkShiftedScalarRatio_eq_radial_mul_phase_mul_normalized
    (a : ℂ) (ha : ‖a‖^2<1) (x : J→X) (anchor : G) (Z : V) (S : J→M)
    (hHerm : ∀ i,(S i).IsHermitian) :
    let u := ginibreClosedHeightReadout anchor (crossoverCompactDecodedChartIncrements Z)
    let R (i : J) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
    let D := ginibreRingGaugedAugmented (crossoverCenterPhysicalBackward x)
      (crossoverCenterPhysicalForward x) R u a
    D.det/(ginibreRingGaugedAugmentedFlat l (k+1) a).det =
      (Real.exp (crossoverBulkShiftedScalarFirstTrace a S).re:ℂ)*
      Complex.exp (crossoverBulkScalarAngularPhase anchor Z)*crossoverBulkNormalizedScalarFactor a x anchor Z S := by
  intro u R D
  let p := crossoverBulkShiftedScalarFirstTrace a S
  let w := crossoverBulkScalarAngularPhase anchor Z
  have hp : p=(p.re:ℂ) := by
    have h := crossoverBulkShiftedScalarFirstTrace_eq_radialWeight_mul a ha S hHerm
    change p=_ at h
    rw [h,Complex.ofReal_re]
  have hExp : Complex.exp p=(Real.exp p.re:ℂ) := by
    conv_lhs => rw [hp,← Complex.ofReal_exp]
  change D.det/(ginibreRingGaugedAugmentedFlat l (k+1) a).det =
    (Real.exp p.re:ℂ)*Complex.exp w*(D.det/(ginibreRingGaugedAugmentedFlat l (k+1) a).det/Complex.exp (p+w))
  rw [← hExp,← Complex.exp_add]
  exact (mul_div_cancel₀ _ (Complex.exp_ne_zero _)).symm

end NHBandPoisson

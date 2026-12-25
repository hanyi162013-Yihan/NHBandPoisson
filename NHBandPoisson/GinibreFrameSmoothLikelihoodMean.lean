module

public import NHBandPoisson.GinibreFrameSmoothClosedLikelihood
public import NHBandPoisson.GinibreFrameTangentLikelihoodMoments
public import NHBandPoisson.GinibreLikelihoodMeanComparison

/-! The only remaining input to the order-L/W smooth mean comparison
is the second moment of the change in the logarithmic action. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameSmoothLikelihoodShiftLog (ε q W : ℝ) (x : U) : ℝ :=
  let Y := ginibreFrameClosedTangentField x
  let X := ginibrePositiveFrameTangentField x
  show ℝ from -W*(ginibrePositiveFrameQuadratic q Y + ginibreFrameFieldClippedRemainder ε q Y -
    ginibrePositiveFrameQuadratic q X - ginibreFrameTangentClippedRemainder ε q x)

theorem ginibreFrameSmoothClosedLikelihood_eq_mul_shift (ε q W : ℝ) (x : U) :
    ginibreFrameSmoothClosedLikelihood ε q W x =
      (ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x) *
        Real.exp (-W*ginibreFrameTangentClippedRemainder ε q x)) *
        Real.exp (ginibreFrameSmoothLikelihoodShiftLog ε q W x) := by
  unfold ginibreFrameSmoothClosedLikelihood ginibreFrameSmoothLikelihoodShiftLog
  dsimp only
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end

set_option maxHeartbeats 5200000 in
theorem exists_ginibreFrameSmoothLikelihood_mean_le_of_shiftLog
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤1 →
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        let Y := ginibreFrameSmoothClosedLikelihood (k:=k) (n:=n) ε q W
        let R := ginibreFrameSmoothLikelihoodShiftLog (k:=k) (n:=n) ε q W
        MemLp R 2 μ →
        |(∫ x, Y x ∂μ)-1| ≤ C*((n+1:ℝ)/W+Real.sqrt (∫ x, (R x)^2 ∂μ)) := by
  obtain ⟨A,hA,hJ⟩ := exists_ginibreFrameDiagonalJacobianTangent_moments hδ hδ' k
  obtain ⟨B,hB,hJ₄⟩ := exists_integral_pow_ginibreFrameJacobianTangent_le hδ hδ' k 4
  obtain ⟨e,D,he,hD,hZ⟩ := exists_ginibreFrameTangentLikelihood_smallScale_moments hδ hδ' k
  obtain ⟨a,K,ha,hK,hY⟩ := exists_integral_pow_ginibreFrameSmoothClosedLikelihood_le hδ hδ' k 2
  let b := 2*(K+B+D)
  let C := 2*(A+D)+Real.sqrt b
  have hb : 0≤b := by unfold b; positivity
  refine ⟨min a e,C,lt_min ha he,by unfold C; positivity,?_⟩
  intro n hn q W ε hq hq' hW hε hCut hh μ Y R hR
  let U := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let J (x : U) := ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x)
  let Z (x : U) := Real.exp (-W*ginibreFrameTangentClippedRemainder ε q x)
  let P (x : U) := J x*Z x
  let h := (n+1:ℝ)/W
  have h₀ : 0≤h := by unfold h; positivity
  obtain ⟨hJI,hJMean,hJSq,hJBound⟩ := hJ hq hq' hW hh
  obtain ⟨hJFour,hJFourBound⟩ := hJ₄ hq hq' hW hh
  obtain ⟨hZI,hZMean,hZSq,hZBound,hZFour,hZFourBound⟩ :=
    hZ hn hq hq' hW hε (hCut.trans (min_le_right _ _)) hh
  obtain ⟨hYSq,hYBound⟩ := hY hn hq hq' hW hε (hCut.trans (min_le_left _ _)) hh
  have hY₀ (x : U) : 0≤Y x := (ginibreFrameSmoothClosedLikelihood_pos ε q W x).le
  have hYMeas : AEStronglyMeasurable Y μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hYSq.aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ Real.sqrt_sq (hY₀ x))
  have hYLp : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hYMeas).mpr hYSq
  have hJMeas : AEStronglyMeasurable J μ := hJI.aestronglyMeasurable
  have hZMeas : AEStronglyMeasurable Z μ := hZI.aestronglyMeasurable
  have hJLp : MemLp (fun x ↦ J x-1) 2 μ :=
    (memLp_two_iff_integrable_sq (hJMeas.sub aestronglyMeasurable_const)).mpr hJSq
  have hZLp : MemLp (fun x ↦ Z x-1) 2 μ :=
    (memLp_two_iff_integrable_sq (hZMeas.sub aestronglyMeasurable_const)).mpr hZSq
  have hProd := abs_integral_mul_sub_one_le_of_sq_error hJI hZI hJLp hZLp
  have hPB : |(∫ x, P x ∂μ)-1|≤2*(A+D)*h := by
    have hCap : Real.sqrt (∫ x, (J x-1)^2 ∂μ)*Real.sqrt (∫ x, (Z x-1)^2 ∂μ)≤(A+D)*h := by
      have hJ' := hJBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) h₀)
      have hZ' := hZBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) h₀)
      exact (mul_le_mul (Real.sqrt_le_sqrt hJ') (Real.sqrt_le_sqrt hZ')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
    exact hProd.2.trans (by linarith only [hJMean,hZMean,hCap])
  have hPoint (x : U) : (P x)^2≤(J x)^4+(Z x)^4 := by
    unfold P
    rw [mul_pow]
    nlinarith only [sq_nonneg ((J x)^2-(Z x)^2),show 0≤(J x)^4 by positivity,show 0≤(Z x)^4 by positivity]
  have hFourI : Integrable (fun x ↦ (J x)^4+(Z x)^4) μ := hJFour.add hZFour
  have hPM : AEStronglyMeasurable P μ := hJMeas.mul hZMeas
  have hPI : Integrable (fun x ↦ (P x)^2) μ := hFourI.mono'
    (hPM.aemeasurable.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint x)
  have hPLp : MemLp P 2 μ := (memLp_two_iff_integrable_sq (hJMeas.mul hZMeas)).mpr hPI
  have hPBound : (∫ x, (P x)^2 ∂μ)≤B+D := (integral_mono hPI hFourI hPoint).trans (by
    rw [integral_add hJFour hZFour]
    exact add_le_add hJFourBound hZFourBound)
  have hSum := (memLp_two_iff_integrable_sq (hYLp.add hPLp).aestronglyMeasurable).mp (hYLp.add hPLp)
  have hSumBound : (∫ x, (Y x+P x)^2 ∂μ)≤b := by
    have hPoint' (x : U) : (Y x+P x)^2≤2*((Y x)^2+(P x)^2) := by
      nlinarith only [sq_nonneg (Y x-P x)]
    have hyI : Integrable (fun x : U ↦ (Y x)^2) μ := hYSq
    have hInt : Integrable (fun x : U ↦ 2*((Y x)^2+(P x)^2)) μ := (hyI.add hPI).const_mul 2
    refine (integral_mono hSum hInt hPoint').trans ?_
    rw [integral_const_mul,integral_add hyI hPI]
    unfold b
    linarith only [hYBound,hPBound]
  have hShift := abs_integral_exp_shift_sub_le hYLp hPLp hR
    (fun x ↦ mul_nonneg (ginibreFrameDiagonalJacobian_pos _).le (Real.exp_nonneg _))
    (ginibreFrameSmoothClosedLikelihood_eq_mul_shift ε q W)
  have hShift' := hShift.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSumBound) (Real.sqrt_nonneg _))
  have heq : (∫ x, Y x ∂μ)-1=((∫ x, Y x ∂μ)-(∫ x, P x ∂μ))+((∫ x, P x ∂μ)-1) := by ring
  rw [heq]
  refine ((abs_add_le _ _).trans (add_le_add hShift' hPB)).trans ?_
  change _ ≤ C*(h+Real.sqrt (∫ x, (R x)^2 ∂μ))
  unfold C
  nlinarith only [mul_nonneg (Real.sqrt_nonneg b) h₀,
    mul_nonneg (show 0≤2*(A+D) by positivity) (Real.sqrt_nonneg (∫ x, (R x)^2 ∂μ))]

end NHBandPoisson

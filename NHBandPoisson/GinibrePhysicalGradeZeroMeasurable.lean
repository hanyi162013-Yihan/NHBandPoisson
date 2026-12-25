module

public import NHBandPoisson.GinibrePhysicalSchurGradeZero
public import NHBandPoisson.GinibreFrameMassJacobian
public import NHBandPoisson.SchurFlagHaarIntensityDensity

/-! Joint measurability of the actual Schur cost and mixed cost
gives a measurable triangular integral on the retained frame law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "B" => FlagLowerEntry (k+1)

theorem measurable_ginibreRingPhysicalSchurCost :
    Measurable (fun p : X × M ↦ ginibreRingPhysicalSchurCost p.1 p.2) := by
  let e := finRotate (l+1)
  let H (p : X × M) (i : J) := ginibreFramePhysicalPrefix p.1 i
  let F (p : X × M) (i : J) := ginibreFrameSiteMass (H p) i
  let S (p : X × M) (i : J) := ginibreFrameSmoothedMass e (H p) i
  have hH (i : J) : Measurable (fun p ↦ H p i) := (measurable_ginibreFramePhysicalPrefix i).comp measurable_fst
  have hStar : Measurable (fun A : M ↦ Aᴴ) := continuous_id.matrix_conjTranspose.measurable
  have hF (i : J) : Measurable (fun p ↦ F p i) :=
    ginibreMeasurable_matrix_mul (hH i) (hStar.comp (hH i))
  have hS (i : J) : Measurable (fun p ↦ S p i) :=
    (((hF (e.symm i)).add (hF i)).add (hF (e i))).const_smul (1/3:ℂ)
  have hInv : Measurable (fun A : M ↦ A⁻¹) := ginibreMeasurable_matrix_inv_of_continuous continuous_id
  have hTerm (i : J) : Measurable (fun p : X × M ↦ (p.2ᴴ*F p i*p.2*(S p i)⁻¹).trace) := by
    have h := ginibreMeasurable_matrix_mul (ginibreMeasurable_matrix_mul
      (ginibreMeasurable_matrix_mul (hStar.comp measurable_snd) (hF i)) measurable_snd)
      (hInv.comp (hS i))
    exact continuous_id.matrix_trace.measurable.comp h
  unfold ginibreRingPhysicalSchurCost ginibreSchurFrameCost ginibreSchurFramePairing
  exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ (fun i _ ↦ hTerm i))

theorem measurable_ginibreRingPhysicalSchurMixedError (a : ℂ) :
    Measurable (fun p : X × M ↦ ginibreRingPhysicalSchurMixedError a p.1 p.2) := by
  have hC := measurable_ginibreRingPhysicalSchurCost (k:=k) (l:=l)
  have hA : Measurable (fun p : X × M ↦ (p.1,(a • (1:M))+p.2)) :=
    measurable_fst.prodMk (measurable_const.add measurable_snd)
  have hB : Measurable (fun p : X × M ↦ (p.1,(1:M))) := measurable_fst.prodMk measurable_const
  have hT : Measurable (fun p : X × M ↦ (2:ℝ)*(((l+1:ℕ):ℂ)*a*star p.2.trace).re) := by
    have he : Continuous (fun T : M ↦ (2:ℝ)*(((l+1:ℕ):ℂ)*a*star T.trace).re) := by fun_prop
    exact he.measurable.comp measurable_snd
  exact (hC.comp hA).sub (((hC.comp hB).const_mul _).add hT |>.add hC)

theorem measurable_ginibreRingPhysicalGradeZeroIntegral (a : ℂ) (z : Fin (k+1) → ℂ) (W : ℝ) :
    Measurable (ginibreRingPhysicalGradeZeroIntegral (l:=l) a · z W) := by
  let T (t : B → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  have hT : Measurable T := continuous_schurFlagUpperOfSpectral.measurable.comp
    (measurable_const.prodMk measurable_id)
  let P (x : X × (B → ℂ)) := (x.1,T x.2)
  have hP : Measurable P := measurable_fst.prodMk (hT.comp measurable_snd)
  have h₁ := (measurable_ginibreRingPhysicalSchurCost.comp hP).const_mul W
  have h₂ := ((measurable_ginibreRingPhysicalSchurMixedError a).comp hP).const_mul W
  have he := (Real.measurable_exp.comp ((h₁.add h₂).neg)).ennreal_ofReal
  exact (he.lintegral_prod_right').const_mul _

end NHBandPoisson

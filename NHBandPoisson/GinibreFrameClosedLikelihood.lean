module

public import NHBandPoisson.GinibreFrameSuccessiveClosureIntegral
public import NHBandPoisson.GinibreFrameTangentFreeDensity

/-! The actual positive partition is the tangent partition times a closed-action likelihood. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameExactPositiveWeight (W : ℕ) (q : ℝ) (x : X) : ℝ≥0∞ :=
  ginibrePositiveFrameConeWeight W q (anchoredConeField (ginibreFrameHaarPath n 1 x))

theorem measurable_ginibreFrameExactPositiveWeight (W : ℕ) (q : ℝ) :
    Measurable (ginibreFrameExactPositiveWeight (k:=k) (n:=n) W q) := by
  have hA : Measurable (anchoredConeField (k:=k+1) (n:=n)) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases measurable_const (fun j ↦ ?_) i
    exact (continuous_hermitianMatrixOfCoordinates (k+1)).measurable.comp (measurable_pi_apply j)
  have hP := (measurePreserving_ginibreFrameHaarPath (k:=k+1) n isUnit_one).measurable
  exact (measurable_ginibrePositiveFrameConeWeight W q).comp (hA.comp hP)

theorem ginibreFrameExactPositiveWeight_eq_closedRemainders (W : ℕ) (q : ℝ) (x : X) :
    ginibreFrameExactPositiveWeight W q x =
      let z := ginibreFrameCloseCoordinates x
      ENNReal.ofReal (Real.exp (-(W:ℝ)*(ginibrePositiveFrameQuadratic q z +
        ∑ i, ginibreFramePairRemainder q (z i,z ((finRotate (n+1)).symm i))))) := by
  unfold ginibreFrameExactPositiveWeight
  rw [anchoredConeField_ginibreFrameHaarPath,ginibrePositiveFrameConeWeight,
    frameMassMarkedAction_eq_tangentQuadratic_add_remainders _ _
      (ginibreFrameCloseCoordinates_increment x)]

def ginibreFrameClosedLikelihood (W : ℕ) (q : ℝ) (x : X) : ℝ≥0∞ :=
  let s := ginibreFrameSuccessiveClosure n (k+1) x
  (s.2*ginibreFrameExactPositiveWeight W q s.1)/(ginibreFrameTangentFreeWeight q W x)

theorem measurable_ginibreFrameClosedLikelihood (W : ℕ) (q : ℝ) :
    Measurable (ginibreFrameClosedLikelihood (k:=k) (n:=n) W q) :=
  ((measurable_ginibreFrameSuccessiveClosure n (k+1)).snd.mul
    ((measurable_ginibreFrameExactPositiveWeight W q).comp
      (measurable_ginibreFrameSuccessiveClosure n (k+1)).fst)).div
    (measurable_ginibreFrameTangentFreeWeight q W)

theorem ginibreFrameClosedLikelihood_eq_exp (W : ℕ) (q : ℝ) (x : X) :
    ginibreFrameClosedLikelihood W q x =
      let s := ginibreFrameSuccessiveClosure n (k+1) x
      let y := ginibreFrameAdditiveCloseCoordinates x
      let z := ginibreFrameCloseCoordinates s.1
      let V := ∑ i, ginibreFramePairRemainder q (z i,z ((finRotate (n+1)).symm i))
      s.2*ENNReal.ofReal (Real.exp (-(W:ℝ)*(ginibrePositiveFrameQuadratic q z+V-
        ginibrePositiveFrameQuadratic q y))) := by
  unfold ginibreFrameClosedLikelihood ginibreFrameTangentFreeWeight
  dsimp only
  rw [ginibreFrameExactPositiveWeight_eq_closedRemainders]
  dsimp only
  rw [div_eq_mul_inv,mul_assoc,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_neg,← Real.exp_add]
  congr 3
  ring

def ginibreFrameClosedAnchoredReadout (u : U) : X :=
  ginibreFrameHaarPath n 1
    (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates u)).1

theorem measurable_ginibreFrameClosedAnchoredReadout :
    Measurable (ginibreFrameClosedAnchoredReadout (k:=k) (n:=n)) :=
  (measurePreserving_ginibreFrameHaarPath (k:=k+1) n isUnit_one).measurable.comp
    ((measurable_ginibreFrameSuccessiveClosure n (k+1)).fst.comp
      measurable_ginibreFrameTangentFreeCoordinates)

theorem lintegral_ginibrePositiveFrameCone_insert_eq_tangent (W : ℕ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
    let Z := ginibreFrameTangentFreePartition (k+1) n q W
    (∫⁻ y : X, ginibrePositiveFrameConeWeight W q (anchoredConeField y)*f y
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure (k+1))) =
      Z*∫⁻ u : U, ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates u)*
        f (ginibreFrameClosedAnchoredReadout u) ∂μ := by
  intro μ Z
  let P := ginibreFrameHaarPath (k:=k+1) n 1
  let S := ginibreFrameSuccessiveClosure n (k+1)
  let R := ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n)
  let G (y : X) := ginibrePositiveFrameConeWeight W q (anchoredConeField y)
  let F (x : X) := ginibreFrameExactPositiveWeight W q x*f (P x)
  let g := ginibreFrameTangentFreeWeight (k:=k+1) (n:=n) q W
  let L (x : X) := ginibreFrameClosedLikelihood W q x*f (P (S x).1)
  have hA : Measurable (anchoredConeField (k:=k+1) (n:=n)) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases measurable_const (fun j ↦ ?_) i
    exact (continuous_hermitianMatrixOfCoordinates (k+1)).measurable.comp (measurable_pi_apply j)
  have hG : Measurable G := (measurable_ginibrePositiveFrameConeWeight W q).comp hA
  have hP : MeasurePreserving P
      (Measure.pi (fun _ : Fin n ↦ ginibreFrameHaarCoordinateMeasure (k+1)))
      (Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure (k+1))) :=
    measurePreserving_ginibreFrameHaarPath n isUnit_one
  have hR : Measurable R := measurable_ginibreFrameTangentFreeCoordinates
  have hg : Measurable g := measurable_ginibreFrameTangentFreeWeight q W
  have hF : Measurable F := (measurable_ginibreFrameExactPositiveWeight W q).mul (hf.comp hP.measurable)
  have hL : Measurable L := (measurable_ginibreFrameClosedLikelihood W q).mul
    (hf.comp (hP.measurable.comp (measurable_ginibreFrameSuccessiveClosure n (k+1)).fst))
  have hD : Measurable (fun x : X ↦
      ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i)))) :=
    (Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      continuous_ginibreFrameHaarLogDensity.measurable.comp (measurable_pi_apply i))).ennreal_ofReal
  obtain ⟨hZ₀,hZ₁,hLaw⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=n) (W:=(W:ℝ))
    hq hδ hδ' hBulk (by exact_mod_cast hW)
  change (∫⁻ y : X, G y*f y ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure (k+1))) =
    Z*∫⁻ u, L (R u) ∂μ
  have hGF : Measurable (fun y : X ↦ G y*f y) := hG.mul hf
  rw [← hP.lintegral_comp hGF,pi_ginibreFrameHaarCoordinateMeasure_eq_density]
  change (∫⁻ x, F x ∂volume.withDensity _) = Z*∫⁻ u, L (R u) ∂μ
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
  simp only [Pi.mul_apply]
  rw [lintegral_ginibreFrameHaar_eq_successiveClosure n (k+1) hF,
    ← lintegral_map (μ:=μ) hL hR,hLaw,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel hZ₀ hZ₁,one_mul,lintegral_withDensity_eq_lintegral_mul _ hg hL]
  apply lintegral_congr
  intro x
  have h0 : g x≠0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hFin : g x≠⊤ := ENNReal.ofReal_ne_top
  change (S x).2*(ginibreFrameExactPositiveWeight W q (S x).1*f (P (S x).1)) =
    g x*((((S x).2*ginibreFrameExactPositiveWeight W q (S x).1)/(g x))*f (P (S x).1))
  have hCancel (a : ℝ≥0∞) : g x*(a/(g x))=a := by
    rw [div_eq_mul_inv,mul_left_comm (g x),ENNReal.mul_inv_cancel h0 hFin,mul_one]
  rw [← mul_assoc,← mul_assoc,hCancel]

theorem ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood
    (W : ℕ) {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
    let Z := ginibreFrameTangentFreePartition (k+1) n q W
    ginibrePositiveFramePartition (k:=k+1) (n:=n) W q =
      Z*∫⁻ u : U, ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates u) ∂μ := by
  rw [ginibrePositiveFramePartition_eq_anchor]
  simpa only [mul_one] using
    (lintegral_ginibrePositiveFrameCone_insert_eq_tangent (k:=k) (n:=n) W hq hδ hδ' hBulk hW
      (f:=fun _ ↦ 1) measurable_const)

end NHBandPoisson

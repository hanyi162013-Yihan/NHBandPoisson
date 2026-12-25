module

public import NHBandPoisson.GinibreClippedLocalRemainder
public import NHBandPoisson.GinibreGaussianOddCancellation
public import NHBandPoisson.GaussianIsotropicProduct
public import NHBandPoisson.GaussianRealCenteredOrdinaryMoments
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Integral.Pi

/-! The Gaussian mean of a clipped odd-cubic remainder is fourth order. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ

theorem integral_sum_fourth_multivariateGaussian_le {v : ℝ≥0} {S : M}
    (hS : S.PosSemidef) (hCov : ((v:ℝ) • (1:M)-S).PosSemidef) :
    let μ := multivariateGaussian (0:E) S
    Integrable (fun x : E ↦ ∑ i, (x i)^4) μ ∧
      (∫ x : E, ∑ i, (x i)^4 ∂μ) ≤ 3*(v:ℝ)^2*(Fintype.card I:ℝ) := by
  intro μ
  let D := (v:ℝ) • (1:M)-S
  let η := gaussianReal 0 v
  let ν := multivariateGaussian (0:E) ((v:ℝ) • (1:M))
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  let F (x : E) := ∑ i, (x i)^4
  have hF : Continuous F := by unfold F; fun_prop
  have hConv : ConvexOn ℝ univ F := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    unfold F
    simp only [smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := (Even.convexOn_pow (𝕜:=ℝ) (show Even (4:ℕ) by decide)).2
      (mem_univ (x i)) (mem_univ (y i)) ha hb hab
    simpa only [smul_eq_mul,PiLp.add_apply,PiLp.smul_apply] using h
  have hN (x : E) : 0≤F x := Finset.sum_nonneg fun i _ ↦ by positivity
  have hI : Integrable (fun x : ℝ ↦ x^4) η :=
    integrable_pow_of_memLp_four (memLp_id_gaussianReal 4) (le_refl _)
  have hLaw : (Measure.pi (fun _ : I ↦ η)).map e=ν :=
    (multivariateGaussian_zero_isotropic_eq_pi (I:=I) v).symm
  have hPiI (i : I) : Integrable (fun x : I → ℝ ↦ (x i)^4) (Measure.pi (fun _ : I ↦ η)) :=
    (measurePreserving_eval (fun _ : I ↦ η) i).integrable_comp_of_integrable hI
  have hFν : Integrable F ν := by
    rw [← hLaw,integrable_map_measure hF.aestronglyMeasurable e.measurable.aemeasurable]
    exact integrable_finsetSum _ (fun i _ ↦ hPiI i)
  have hInt : (∫ x, F x ∂ν)=3*(v:ℝ)^2*(Fintype.card I:ℝ) := by
    rw [← hLaw,integral_map e.measurable.aemeasurable hF.aestronglyMeasurable]
    change (∫ x : I → ℝ, ∑ i, (x i)^4 ∂Measure.pi (fun _ : I ↦ η))=_
    rw [integral_finsetSum _ (fun i _ ↦ hPiI i)]
    have hTerm (i : I) : (∫ x : I → ℝ, (x i)^4 ∂Measure.pi (fun _ : I ↦ η))=3*(v:ℝ)^2 := by
      rw [integral_comp_eval (μ:=fun _ : I ↦ η) (i:=i)
        (show AEStronglyMeasurable (fun x : ℝ ↦ x^4) η from (continuous_id.pow _).aestronglyMeasurable)]
      exact integral_four_gaussianReal_zero v
    simp only [hTerm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have hEq : S+D=(v:ℝ) • (1:M) := by unfold D; abel
  have hJ := integral_le_of_multivariateGaussian_covariance_add hS hCov hF hConv hN
    (show Integrable F (multivariateGaussian (0:E) (S+D)) by rw [hEq]; exact hFν)
  rw [hEq,hInt] at hJ
  exact hJ

theorem abs_integral_ginibreClippedCubicRemainder_le {v : ℝ≥0} {S : M}
    (hS : S.PosSemidef) (hCov : ((v:ℝ) • (1:M)-S).PosSemidef)
    {T C : ℝ} (hT : 0<T) (hC : 0≤C) (P : E [×3]→L[ℝ] ℝ)
    {F : E → ℝ} (hF : Continuous F)
    (h4 : ∀ x, |F x-P (fun _ ↦ ginibreEuclideanClip T x)|≤C*‖ginibreEuclideanClip T x‖^4) :
    let μ := multivariateGaussian (0:E) S
    Integrable F μ ∧
      |∫ x, F x ∂μ|≤3*C*(Fintype.card I:ℝ)^2*(v:ℝ)^2 := by
  intro μ
  let G := ginibreEuclideanClip (I:=I) T
  let B (x : E) := P (fun _ ↦ G x)
  let R (x : E) := F x-B x
  let d := (Fintype.card I:ℝ)
  have hG : Continuous G := (contDiff_ginibreEuclideanClip T).continuous
  have hB : Continuous B := P.cont.comp (continuous_pi fun _ ↦ hG)
  have hR : Continuous R := hF.sub hB
  have hBnd (x : E) : |B x|≤‖P‖*(2*T*Real.sqrt d)^3 := by
    change |P (fun _ ↦ G x)|≤_
    rw [← Real.norm_eq_abs]
    refine (P.le_opNorm _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_ginibreEuclideanClip_le hT x) 3) (norm_nonneg _)
  have hBI : Integrable B μ := integrable_of_measurable_abs_le hB.measurable hBnd
  have hZero : (∫ x, B x ∂μ)=0 := integral_odd_multivariateGaussian_zero_eq_zero hS hB.measurable
    (fun x ↦ by unfold B G; rw [ginibreEuclideanClip_neg,ginibreCubicPowerSeries_odd])
  have hDom (x : E) : |R x|≤C*d*∑ i, (x i)^4 := by
    refine (h4 x).trans ?_
    calc
      _ ≤ C*(d*∑ i, min ((x i)^4) ((2*T)^2*(x i)^2)) :=
        mul_le_mul_of_nonneg_left (norm_ginibreEuclideanClip_pow_four_le hT x) hC
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
          (by positivity)
  obtain ⟨hPI,hPBound⟩ := integral_sum_fourth_multivariateGaussian_le hS hCov
  let Q (x : E) := C*d*∑ i, (x i)^4
  have hQI : Integrable Q μ := hPI.const_mul _
  have hRI : Integrable R μ := hQI.mono' hR.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hDom x)
  have hEq : F = fun x ↦ R x+B x := by funext x; unfold R; ring
  refine ⟨hEq.symm ▸ hRI.add hBI,?_⟩
  rw [hEq,integral_add hRI hBI,hZero,add_zero]
  calc
    _ ≤ ∫ x, |R x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, Q x ∂μ := integral_mono hRI.abs hQI hDom
    _ ≤ _ := by
      unfold Q
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hPBound (by positivity)).trans_eq (by unfold d; ring)

end NHBandPoisson

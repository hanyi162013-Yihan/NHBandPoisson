module

public import NHBandPoisson.GinibreFrameTangentGaussian
public import NHBandPoisson.CenteredRingGaussianInnovation
public import NHBandPoisson.GaussianIndependentMatrixBlocks
public import NHBandPoisson.GaussianMatrixCovarianceBound

/-! The full matrix bridge in orthonormal coordinates has covariance bounded by a constant over the width. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped NNReal Matrix

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "K" => GinibreHermitianComponent k
local notation "T" => RingIncrements (n+1)
local notation "V" => EuclideanSpace ℝ (I × K)

def ginibreFrameTangentCoordinates (x : K → T) : V :=
  WithLp.toLp 2 (fun p ↦ (x p.2).val p.1)

theorem measurable_ginibreFrameTangentCoordinates :
    Measurable (ginibreFrameTangentCoordinates (k:=k) (n:=n)) := by
  apply (MeasurableEquiv.toLp 2 ((I×K) → ℝ)).measurable.comp
  exact measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.1).comp (measurable_subtype_coe.comp (measurable_pi_apply p.2))

end

theorem exists_ginibreFrameTangentCoordinates_covariance_bound {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C > (0:ℝ), ∀ (k n : ℕ) {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      let v := (C/W).toNNReal
      let M := Matrix (Fin (n+1) × GinibreHermitianComponent k) (Fin (n+1) × GinibreHermitianComponent k) ℝ
      ∃ S : M, S.PosSemidef ∧ ((v:ℝ) • (1:M)-S).PosSemidef ∧
        (ginibrePositiveFrameTangentGaussian k n q W).map ginibreFrameTangentCoordinates =
          multivariateGaussian (0:EuclideanSpace ℝ (Fin (n+1) × GinibreHermitianComponent k)) S := by
  obtain ⟨D,hD,hInn⟩ := exists_quadraticRingGaussianIncrementLaw_centered_innovation_of_bulk hδ hδ'
  refine ⟨D^2,by positivity,?_⟩
  intro k n q W hq hq' hW v M
  let I := Fin (n+1)
  let K := GinibreHermitianComponent k
  let T := RingIncrements (n+1)
  obtain ⟨A,hCol,hRow,hZero,hLaw⟩ := hInn hq hq' n
  let a := (Real.sqrt W)⁻¹
  let B := a • A
  let G : M := gaussianRepeatedBlock B
  let r := a*D
  let ν := stdGaussian (EuclideanSpace ℝ I)
  let S := G*Gᴴ
  have ha : 0<a := inv_pos.mpr (Real.sqrt_pos.mpr hW)
  have hNorm : ‖rectangularEuclideanLinear G‖≤r := by
    apply norm_rectangularEuclideanLinear_gaussianRepeatedBlock_le B (by positivity)
    · intro i
      simp only [B,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_abs_matrix_col_le_of_sum_abs_mulVec_le Aᵀ hRow i) ha.le
    · intro j
      simp only [B,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_abs_matrix_col_le_of_sum_abs_mulVec_le A hCol j) ha.le
  have hv : (v:ℝ)=r^2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    unfold r a
    rw [mul_pow,inv_pow,Real.sq_sqrt hW.le]
    ring
  refine ⟨S,posSemidef_self_mul_conjTranspose G,?_,?_⟩
  · rw [hv]
    exact posSemidef_smul_one_sub_gram G (by positivity) hNorm
  ·
    let u (x : T) : EuclideanSpace ℝ I := WithLp.toLp 2 x.val
    let f := scaledCenteredRingIncrement n W
    let z := rectangularEuclideanLinear A
    have hu : Measurable u := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp measurable_subtype_coe
    have hf : Measurable f := (continuous_scaledCenteredRingIncrement n W).measurable
    have hz : Measurable z := z.continuous.measurable
    have hEq : u ∘ f ∘ z = rectangularEuclideanLinear B := by
      funext x
      apply PiLp.ext
      intro i
      have hZ := hZero x.ofLp
      simp only [Function.comp_apply,u,f,scaledCenteredRingIncrement,addRingMeanEquiv_symm_fst]
      change a*(quadraticRingCenteredIncrement (z x) i)=rectangularEuclideanLinear B x i
      simp only [quadraticRingCenteredIncrement,rectangularEuclideanLinear_apply,z,B,Matrix.smul_mulVec,
        Pi.smul_apply,smul_eq_mul]
      rw [hZ,zero_div,sub_zero]
    have hU : (quadraticRingGaussianIncrementLaw q W n : Measure T).map u =
        ν.map (rectangularEuclideanLinear B) := by
      rw [hLaw hW,Measure.map_map hu hf,Measure.map_map (hu.comp hf) hz]
      exact congrArg (fun g ↦ ν.map g) hEq
    let F (x : K → T) (p : K) := u (x p)
    have hF : Measurable F := measurable_pi_iff.mpr fun p ↦ hu.comp (measurable_pi_apply p)
    have hComp : gaussianFlattenBlocks ∘ F=ginibreFrameTangentCoordinates := rfl
    rw [← hComp,← Measure.map_map measurable_gaussianFlattenBlocks hF]
    unfold ginibrePositiveFrameTangentGaussian
    change ((Measure.pi fun _ : K ↦ (quadraticRingGaussianIncrementLaw q W n : Measure T)).map
      (fun x p ↦ u (x p))).map gaussianFlattenBlocks=_
    rw [Measure.pi_map_pi (fun _ ↦ hu.aemeasurable)]
    simp only [hU]
    rw [map_gaussianFlattenBlocks_pi_stdGaussian_map,map_stdGaussian_rectangularEuclideanLinear]

end NHBandPoisson

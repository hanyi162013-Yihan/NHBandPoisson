module

public import NHBandPoisson.GinibreRedistributedIntegrability
public import NHBandPoisson.CrossoverRankOneSchurIntegral
public import NHBandPoisson.GinibreWishartFieldMoments

/-! At a fixed frame the radial determinant is a polynomial with
uniform growth over compact angular fields. The original square
Wishart radial law therefore admits the signed radial-first integral. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "Ω" => (J→M)×(J→ComplexUnitary F)
local notation "I" => J×F
local notation "P" => Fin ((k+1)*l)

set_option maxHeartbeats 5100000 in
theorem integrable_ginibreRingRedistributedIntegrand_fixedFrame (w : ℝ≥0) (hw : 0<w)
    (n : ℕ) (z : F→ℂ) (A : M) (Q : Matrix I F ℂ) (U : Matrix I P ℂ) :
    Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n)
      ((Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+1) (k+1))).prod
        (Measure.pi (fun _ : J ↦ complexUnitaryHaar F))) := by
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+1) (k+1))
  let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
  let E (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
  let B (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
  let c := ginibreFactoredDeterminantPolynomial D z E B ginibreRingOrdinaryWeight n
  let a := ∑ p ∈ c.support, ‖c.coeff p‖
  let f (x : Ω) (i : J) := x.1 i*(x.2 i).val
  let g (x : Ω) (i : J) := (x.2 i).valᴴ
  let H (x : Ω) := ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n
  have hI : Integrable (fun R : J→M ↦ (1+‖R‖)^c.totalDegree) μ :=
    integrable_ginibreScaledWishartField_one_add_norm_pow w hw (k+1) (Nat.succ_pos k) le_rfl c.totalDegree
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hH : Measurable H := measurable_ginibreRingRedistributedIntegrand_pair z A Q U
  refine ((hI.comp_fst (ν:=ν)).const_mul (a*(k+1:ℝ)^c.totalDegree)).mono' hH.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hScale : 1≤(k+1:ℝ)*(1+‖x.1‖) := by
    have hK : 1≤(k+1:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
    exact one_le_mul_of_one_le_of_one_le hK (by linarith only [norm_nonneg x.1])
  have hb (i : J) (j h : F) : ‖f x i j h‖≤(k+1:ℝ)*(1+‖x.1‖) := by
    unfold f
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : F,(1+‖x.1‖) := Finset.sum_le_sum fun t _ ↦ by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_complexUnitary_entry_le_one _ _ _)).trans
          (((Matrix.norm_entry_le_entrywise_sup_norm _).trans (norm_le_pi_norm x.1 i)).trans (by linarith))
      _ = _ := by simp [nsmul_eq_mul,Nat.cast_succ]; ring
  have hg (i : J) (j h : F) : ‖g x i j h‖≤(k+1:ℝ)*(1+‖x.1‖) := by
    unfold g
    rw [Matrix.conjTranspose_apply,norm_star]
    exact (norm_complexUnitary_entry_le_one _ _ _).trans hScale
  have hEq : H x=MvPolynomial.eval (ginibrePolarPolynomialValues (f x) (g x)) c :=
    (eval_ginibreFactoredDeterminantPolynomial D z E B ginibreRingOrdinaryWeight n (f x) (g x)).symm
  change ‖H x‖≤_
  rw [hEq]
  apply (norm_eval_crossoverPolynomial_le c _ hScale ?_).trans_eq
  · rw [mul_pow,mul_assoc]
  · rintro ⟨flag,i,j,h⟩
    cases flag
    · exact hg i j h
    · exact hb i j h

end NHBandPoisson

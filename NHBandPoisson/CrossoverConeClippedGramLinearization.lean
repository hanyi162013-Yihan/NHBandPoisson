module

public import NHBandPoisson.CrossoverConeEulerHermitianReadout
public import Mathlib.Analysis.Calculus.MeanValue

/-! The clipped actual Gram chart admits a global quadratic bound
around its linear Hermitian tangent. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "F[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)

open scoped Matrix.Norms.Frobenius in
private def crossoverConeFrobeniusLinearReadout (k : ℕ) : M[k] →ₗ[ℝ] F[k] :=
  crossoverConeFrobeniusCoordinates k

open scoped Matrix.Norms.Elementwise

theorem exists_norm_sub_fderiv_zero_le_squared
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, ‖u‖ ≤ r →
      ‖f u-f 0-(fderiv ℝ f 0) u‖ ≤ C*‖u‖^2 := by
  let d := fderiv ℝ f
  have hd : ContDiff ℝ 1 d := hf.fderiv_right (by norm_num)
  have hdd : Continuous (fun x ↦ ‖fderiv ℝ d x‖) := (hd.continuous_fderiv (by norm_num)).norm
  let B := Metric.closedBall (0:E) r
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:E) r).image hdd).bddAbove
  have hCap (x : E) (hx : x ∈ B) : ‖fderiv ℝ d x‖ ≤ C := hC ⟨x,hx,rfl⟩
  have hzero : (0:E) ∈ B := Metric.mem_closedBall_self hr.le
  have hC₀ : 0 ≤ C := (norm_nonneg (fderiv ℝ d (0:E))).trans (hCap 0 hzero)
  have hLip (x : E) (hx : x ∈ B) : ‖d x-d 0‖ ≤ C*‖x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x (_ : x ∈ B) ↦ hd.differentiable (by norm_num) x)
      hCap (convex_closedBall (0:E) r) hzero hx
    simpa only [sub_zero] using h
  refine ⟨C,hC₀,?_⟩
  intro u hu
  have hCap' (x : E) (hx : x ∈ Metric.closedBall (0:E) ‖u‖) :
      ‖fderiv ℝ f x-fderiv ℝ f 0‖ ≤ C*‖u‖ := by
    have hx' : ‖x‖ ≤ ‖u‖ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    apply (hLip x ?_).trans (mul_le_mul_of_nonneg_left hx' hC₀)
    simpa only [B,Metric.mem_closedBall,dist_zero_right] using hx'.trans hu
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ f 0)
    (fun x (_ : x ∈ Metric.closedBall (0:E) ‖u‖) ↦ hf.differentiable (by norm_num) x)
    hCap' (convex_closedBall (0:E) ‖u‖) (Metric.mem_closedBall_self (norm_nonneg u))
    (by simp [Metric.mem_closedBall,dist_zero_right] : u ∈ Metric.closedBall (0:E) ‖u‖)
  simpa only [sub_zero,pow_two,mul_assoc] using h

/-- The fixed-radius clipping used on the factor product mesh. -/
def crossoverConeClippedEulerFactorReadout (k : ℕ) (r : ℝ) (u : E[k+1]) : M[k+1] :=
  if ‖u‖ ≤ r then crossoverCholeskyGaussianIncrement (WithLp.ofLp u) else 1

theorem measurable_crossoverConeClippedEulerFactorReadout (k : ℕ) (r : ℝ) :
    Measurable (crossoverConeClippedEulerFactorReadout k r) :=
  (continuous_ginibreFrameTriangular_allRanks.measurable.comp
    (measurable_ginibreHermitianTangentOfComponents.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).continuous.measurable)).ite
    (measurableSet_le continuous_norm.measurable measurable_const) measurable_const

theorem crossoverConeClippedEulerFactorReadout_lower (k : ℕ) (r : ℝ) (u : E[k+1]) :
    (crossoverConeClippedEulerFactorReadout k r u).IsLowerTriangular := by
  unfold crossoverConeClippedEulerFactorReadout
  split
  · exact ginibreFrameTriangular_lower _
  · exact Matrix.blockTriangular_one

theorem crossoverConeClippedEulerFactorReadout_realDiag (k : ℕ) (r : ℝ) (u : E[k+1]) (i : Fin (k+1)) :
    star (crossoverConeClippedEulerFactorReadout k r u i i) =
      crossoverConeClippedEulerFactorReadout k r u i i := by
  unfold crossoverConeClippedEulerFactorReadout
  split
  · simp only [crossoverCholeskyGaussianIncrement,ginibreFrameTriangular_diag,
      Complex.star_def,Complex.conj_ofReal]
  · simp only [Matrix.one_apply_eq,star_one]

theorem crossoverConeFactorGramChart_identity (k : ℕ) (u : E[k+1]) :
    crossoverConeFactorGramChart (1 : M[k+1]) u =
      let A := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
      A*Aᴴ := by
  unfold crossoverConeFactorGramChart crossoverConeDiagonalIncrementGram
  simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one,Matrix.one_mul]
  let A := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  change (1*(A*Aᴴ))*(1:M[k+1])ᴴ = A*Aᴴ
  rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

set_option maxHeartbeats 2000000 in
theorem exists_norm_crossoverConeClippedEulerFactorReadout_gram_sub_tangent_le (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E[k+1],
      ‖crossoverConeFrobeniusCoordinates (k+1)
          (crossoverConeGramReadout (crossoverConeClippedEulerFactorReadout k r u) -
            1 - crossoverConeEulerHermitianReadout k u)‖ ≤ C*‖u‖^2 := by
  let L : M[k+1] →L[ℝ] F[k+1] :=
    (crossoverConeFrobeniusLinearReadout (k+1)).toContinuousLinearMap
  let Φ := crossoverConeFactorGramChart (1 : M[k+1])
  let D := crossoverConeEulerHermitianReadout k
  have hΦ : ContDiff ℝ 2 Φ := contDiff_crossoverConeFactorGramChart 1 2
  have hΦ₀ : Φ 0 = 1 := by
    rw [show Φ 0 = (1:M[k+1])*(1:M[k+1])ᴴ from crossoverConeFactorGramChart_zero 1,
      Matrix.conjTranspose_one,Matrix.mul_one]
  have hD : fderiv ℝ (L ∘ Φ) 0 = L.comp D :=
    (L.hasFDerivAt.comp 0 ((hΦ.differentiable (by norm_num) 0).hasFDerivAt)).fderiv
  obtain ⟨C,hC,hBound⟩ := exists_norm_sub_fderiv_zero_le_squared (L ∘ Φ) (L.contDiff.comp hΦ) hr
  refine ⟨C+‖L.comp D‖/r,by positivity,?_⟩
  intro u
  change ‖L _‖ ≤ _
  by_cases hu : ‖u‖ ≤ r
  · unfold crossoverConeClippedEulerFactorReadout
    rw [ite_eq_left hu]
    let A := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
    change ‖L (A*Aᴴ-1-D u)‖ ≤ _
    rw [← show Φ u = A*Aᴴ from crossoverConeFactorGramChart_identity k u,map_sub,map_sub]
    have h := hBound u hu
    rw [hD] at h
    change ‖L (Φ u)-L (Φ 0)-L (D u)‖ ≤ _ at h
    rw [hΦ₀] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg (norm_nonneg (L.comp D)) hr.le)) (sq_nonneg _))
  · unfold crossoverConeClippedEulerFactorReadout
    rw [ite_eq_right hu]
    change ‖L ((1:M[k+1])*1ᴴ-1-D u)‖ ≤ _
    rw [Matrix.conjTranspose_one,Matrix.mul_one,sub_self,zero_sub,map_neg,norm_neg]
    calc
      _ ≤ ‖L.comp D‖*‖u‖ := (L.comp D).le_opNorm _
      _ ≤ (‖L.comp D‖/r)*‖u‖^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hr]
        have hn : r ≤ ‖u‖ := le_of_not_ge hu
        nlinarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg (norm_nonneg (L.comp D)) (norm_nonneg u))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end NHBandPoisson

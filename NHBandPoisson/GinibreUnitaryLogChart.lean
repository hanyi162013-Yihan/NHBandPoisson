module

public import NHBandPoisson.GinibreMatrixLogChart

/-! Hermitian logarithmic coordinates for unitary matrices near the identity. -/

@[expose] public noncomputable section

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator NNReal Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem ginibreMatrixConjTranspose_lipschitz :
    LipschitzWith (k : ℝ≥0) (star : M → M) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simp only [dist_eq_norm,← star_sub,NNReal.coe_natCast]
    exact ginibreMatrixOperatorNorm_conjTranspose_le (A-B)

theorem ginibreMatrixExponential_conjTranspose (X : M) :
    (ginibreMatrixExponential X)ᴴ = ginibreMatrixExponential Xᴴ :=
  @NormedSpace.star_exp M _ _ _ _ _ ⟨ginibreMatrixConjTranspose_lipschitz.continuous⟩ X

theorem eventually_ginibreMatrixLogNear_skewAdjoint :
    letI : TopologicalSpace M := operatorTopology
    ∀ᶠ U : M in 𝓝 (1:M), U ∈ unitary M →
      (ginibreMatrixLogNear U)ᴴ = -ginibreMatrixLogNear U := by
  let : TopologicalSpace M := operatorTopology
  have hLog : Tendsto (ginibreMatrixLogNear (k:=k)) (𝓝 (1:M)) (𝓝 (0:M)) := by
    have h := (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k)).continuousAt
    rw [ContinuousAt,ginibreMatrixLogNear_one] at h
    exact h
  have hStar : Tendsto (fun U : M ↦ (ginibreMatrixLogNear U)ᴴ) (𝓝 (1:M)) (𝓝 (0:M)) := by
    have h := ginibreMatrixConjTranspose_lipschitz.continuous.continuousAt (x:=(0:M))
    rw [ContinuousAt,star_zero] at h
    exact h.comp hLog
  have hNeg : Tendsto (fun U : M ↦ -ginibreMatrixLogNear U) (𝓝 (1:M)) (𝓝 (0:M)) := by
    simpa only [neg_zero] using hLog.neg
  filter_upwards [eventually_ginibreMatrixExponential_logNear (k:=k),
    hStar.eventually (eventually_ginibreMatrixLogNear_exp (k:=k)),
    hNeg.eventually (eventually_ginibreMatrixLogNear_exp (k:=k))] with U hU hSU hNU hUnitary
  have hexp : ginibreMatrixExponential (ginibreMatrixLogNear U)ᴴ =
      ginibreMatrixExponential (-ginibreMatrixLogNear U) := by
    rw [← ginibreMatrixExponential_conjTranspose,← ginibreMatrixExponential_nonsing_inv,hU]
    exact (Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hUnitary)).symm
  rw [← hSU,hexp,hNU]

def ginibreHermitianLogNear (U : M) : M := (-Complex.I) • ginibreMatrixLogNear U

theorem eventually_ginibreHermitianLogNear_isHermitian :
    letI : TopologicalSpace M := operatorTopology
    ∀ᶠ U : M in 𝓝 (1:M), U ∈ unitary M → (ginibreHermitianLogNear U).IsHermitian := by
  filter_upwards [eventually_ginibreMatrixLogNear_skewAdjoint (k:=k)] with U h hU
  rw [Matrix.IsHermitian,ginibreHermitianLogNear,Matrix.conjTranspose_smul,h hU,
    star_neg,Complex.star_def,Complex.conj_I,neg_neg,smul_neg,neg_smul]

theorem ginibre_I_smul_hermitianLogNear (U : M) :
    Complex.I • ginibreHermitianLogNear U = ginibreMatrixLogNear U := by
  rw [ginibreHermitianLogNear,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem ginibreHermitianExponential_real_smul_add (X : M)
    (a b : ℝ) (ha : (a • X).IsHermitian) (hb : (b • X).IsHermitian)
    (hab : ((a+b) • X).IsHermitian) :
    ginibreHermitianExponential ((a+b) • X) hab =
      ginibreHermitianExponential (a • X) ha * ginibreHermitianExponential (b • X) hb := by
  apply Subtype.ext
  change ginibreMatrixExponential (Complex.I • ((a+b) • X)) =
    ginibreMatrixExponential (Complex.I • (a • X))*ginibreMatrixExponential (Complex.I • (b • X))
  rw [add_smul,smul_add]
  exact ginibreMatrixExponential_add_of_commute
    ((((Commute.refl X).smul_left a).smul_right b).smul_left Complex.I |>.smul_right Complex.I)

end NHBandPoisson

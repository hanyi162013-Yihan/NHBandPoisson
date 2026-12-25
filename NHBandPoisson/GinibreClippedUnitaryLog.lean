module

public import NHBandPoisson.GinibreUnitaryLogChart
public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! A symmetric neighborhood of the identity carries a measurable
Hermitian logarithm, extended by zero off the neighborhood. -/

@[expose] public noncomputable section

open Matrix NormedSpace MeasureTheory Filter Set
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem eventually_ginibreHermitianLogNear_inv :
    letI : TopologicalSpace M := operatorTopology
    ∀ᶠ X : M in 𝓝 (1:M), ginibreHermitianLogNear X⁻¹ = -ginibreHermitianLogNear X := by
  let : TopologicalSpace M := operatorTopology
  have hLog : Tendsto (ginibreMatrixLogNear (k:=k)) (𝓝 (1:M)) (𝓝 (0:M)) := by
    have h := (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k)).continuousAt
    rw [ContinuousAt,ginibreMatrixLogNear_one] at h
    exact h
  have hNeg : Tendsto (fun X : M ↦ -ginibreMatrixLogNear X) (𝓝 (1:M)) (𝓝 (0:M)) := by
    simpa only [neg_zero] using hLog.neg
  filter_upwards [eventually_ginibreMatrixExponential_logNear (k:=k),
    hNeg.eventually (eventually_ginibreMatrixLogNear_exp (k:=k))] with X hX hN
  change ginibreMatrixLogNear (ginibreMatrixExponential (-ginibreMatrixLogNear X)) =
    -ginibreMatrixLogNear X at hN
  rw [← ginibreMatrixExponential_nonsing_inv,hX] at hN
  simp only [ginibreHermitianLogNear,hN,smul_neg]

theorem ginibreHermitianLog_on_ball :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ Metric.ball (1:M) δ,
      ContinuousAt (ginibreMatrixLogNear (k:=k)) X ∧
      ginibreHermitianLogNear X⁻¹ = -ginibreHermitianLogNear X ∧
      (X ∈ unitary M → (ginibreHermitianLogNear X).IsHermitian) ∧
      ginibreMatrixExponential (ginibreMatrixLogNear X) = X := by
  let : TopologicalSpace M := operatorTopology
  have hCont : ∀ᶠ X : M in 𝓝 (1:M), ContinuousAt (ginibreMatrixLogNear (k:=k)) X :=
    (ginibreMatrixLogNear_contDiffAt (k:=k)).eventually (by norm_num) |>.mono
      (fun _ h ↦ h.continuousAt)
  exact Metric.eventually_nhds_iff_ball.mp
    (hCont.and ((eventually_ginibreHermitianLogNear_inv (k:=k)).and
      ((eventually_ginibreHermitianLogNear_isHermitian (k:=k)).and
        (eventually_ginibreMatrixExponential_logNear (k:=k)))))

set_option maxHeartbeats 1200000 in
theorem exists_ginibreClippedUnitaryLog :
    ∃ (A : Set U) (ζ : U → M), IsOpen A ∧ (1 : U) ∈ A ∧
      (∀ u : U, u⁻¹ ∈ A ↔ u ∈ A) ∧ Measurable ζ ∧
      (∀ u : U, ζ u⁻¹ = -ζ u) ∧ (∀ u : U, (ζ u).IsHermitian) ∧
      (∀ u ∈ A, ζ u = ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u) = u.val) ∧
      (∀ u ∉ A, ζ u = 0) := by
  obtain ⟨δ,hδ,hBall⟩ := ginibreHermitianLog_on_ball (k:=k)
  let V : Set U := Subtype.val ⁻¹' Metric.ball (1:M) δ
  let A : Set U := V ∩ (Inv.inv ⁻¹' V)
  have hVal : Continuous (Subtype.val : U → M) := continuous_subtype_val
  have hV : IsOpen V := Metric.isOpen_ball.preimage hVal
  have hStar : Continuous (fun u : U ↦ (u.val)ᴴ) :=
    ginibreMatrixConjTranspose_lipschitz.continuous.comp hVal
  have hInvC : Continuous (Inv.inv : U → U) := hStar.subtype_mk (fun u ↦ (u⁻¹).property)
  have hA : IsOpen A := hV.inter (hV.preimage hInvC)
  have hOneV : (1:U) ∈ V := by
    change (1:M) ∈ Metric.ball (1:M) δ
    exact Metric.mem_ball_self hδ
  have hOne : (1:U) ∈ A := by
    refine ⟨hOneV,?_⟩
    change (1:U)⁻¹ ∈ V
    rw [inv_one]
    exact hOneV
  have hInv (u : U) : u⁻¹ ∈ A ↔ u ∈ A := by
    change (u⁻¹ ∈ V ∧ (u⁻¹)⁻¹ ∈ V) ↔ (u ∈ V ∧ u⁻¹ ∈ V)
    rw [inv_inv,and_comm]
  classical
  let ζ (u : U) : M := if u ∈ A then ginibreHermitianLogNear u.val else 0
  have hζ : Measurable ζ := by
    refine Measurable.of_eval_matrix ζ fun i j ↦ ?_
    have hC : ContinuousOn (fun u : U ↦ ginibreHermitianLogNear u.val i j) A := by
      intro u hu
      have hLog := (hBall u.val hu.1).1
      have hScl : Continuous (fun X : M ↦ (-Complex.I) • X) :=
        ((-Complex.I) • (1 : M →L[ℂ] M)).continuous
      have hS : ContinuousAt (fun X : M ↦ ginibreHermitianLogNear X) u.val := hScl.continuousAt.comp hLog
      have hE : Continuous (fun X : M ↦ X i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (hE.continuousAt.comp (hS.comp hVal.continuousAt)).continuousWithinAt
    have hZ : ContinuousOn (fun _ : U ↦ (0:ℂ)) Aᶜ := continuous_const.continuousOn
    have hP := hC.measurable_piecewise hZ hA.measurableSet
    have hEq : (fun u ↦ ζ u i j) = A.piecewise (fun u ↦ ginibreHermitianLogNear u.val i j) (fun _ ↦ 0) := by
      funext u
      by_cases hu : u ∈ A
      · simp only [ζ,ite_eq_left hu,Set.piecewise]
      · simp only [ζ,ite_eq_right hu,Set.piecewise,Matrix.zero_apply]
    exact hEq.symm ▸ hP
  refine ⟨A,ζ,hA,hOne,hInv,hζ,?_,?_,?_,?_⟩
  · intro u
    by_cases hu : u ∈ A
    · simp only [ζ,ite_eq_left hu,ite_eq_left ((hInv u).mpr hu)]
      have he : (u⁻¹).val = u.val⁻¹ :=
        (Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem u.property)).symm
      rw [he]
      exact (hBall u.val hu.1).2.1
    · rw [show ζ u = 0 by simp [ζ,hu],neg_zero]
      simp [ζ,mt (hInv u).mp hu]
  · intro u
    by_cases hu : u ∈ A
    · simpa only [ζ,ite_eq_left hu] using (hBall u.val hu.1).2.2.1 u.property
    · simpa only [ζ,ite_eq_right hu] using (Matrix.isHermitian_zero : (0:M).IsHermitian)
  · intro u hu
    simp only [ζ,ite_eq_left hu,true_and,ginibre_I_smul_hermitianLogNear]
    exact (hBall u.val hu.1).2.2.2
  · intro u hu
    simp [ζ,hu]

end NHBandPoisson

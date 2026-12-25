module

public import NHBandPoisson.CrossoverConeAdditiveGaussianDensity

/-! On an additive orbit, the Haar-averaged Gaussian shift weight is
a scalar Gaussian factor times the Harish-Chandra orbital integral. -/

public noncomputable section

open Filter Function Matrix MeasureTheory Unitary
open scoped ENNReal InnerProductSpace RealInnerProductSpace Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem ginibreOrbitalRealIntegral_symm {k : ℕ} (x y : V[k]) :
    ginibreOrbitalRealIntegral x y = ginibreOrbitalRealIntegral y x := by
  let H := complexUnitaryHaar (Fin k)
  let f := ginibreOrbitalRealWeight x y
  let g := ginibreOrbitalRealWeight y x
  have hg := (continuous_ginibreOrbitalRealWeight y x).measurable
  have hInv := measurePreserving_inv_complexUnitaryHaar (I := Fin k)
  have h := integral_map (μ := H) hInv.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hInv.map_eq] at h
  change (∫ u, f u ∂H) = ∫ u, g u ∂H
  rw [h]
  apply integral_congr_ae
  filter_upwards with u
  have hu : (u⁻¹ : U[k]).val = u.valᴴ := rfl
  change ginibreOrbitalRealWeight x y u = ginibreOrbitalRealWeight y x u⁻¹
  unfold ginibreOrbitalRealWeight ginibrePairedOrbitalExponent
  rw [hu,Matrix.conjTranspose_conjTranspose]
  apply congrArg (fun z : ℂ ↦ Real.exp z.re)
  let D (x : V[k]) : M[k] := Matrix.diagonal fun i ↦ (x i:ℂ)
  simpa only [D,Matrix.mul_assoc] using Matrix.trace_mul_comm (u.valᴴ*D x) (u.val*D y)

theorem ginibreOrbitalRealIntegral_smul_move {k : ℕ} (r : ℝ) (x y : V[k]) :
    ginibreOrbitalRealIntegral (r • x) y = ginibreOrbitalRealIntegral x (r • y) := by
  let v := (1:U[k])
  rw [← integral_exp_inner_ginibreHermitianOrbitalReadout (r • x) y v,
    ← integral_exp_inner_ginibreHermitianOrbitalReadout x (r • y) v]
  apply integral_congr_ae
  filter_upwards with u
  change Real.exp ⟪ginibreHermitianOrbitalReadout ((fun i ↦ r*x i),u),ginibreHermitianOrbitalReadout (y,v)⟫ =
    Real.exp ⟪ginibreHermitianOrbitalReadout (x,u),ginibreHermitianOrbitalReadout ((fun i ↦ r*y i),v)⟫
  rw [ginibreHermitianOrbitalReadout_smul,ginibreHermitianOrbitalReadout_smul,
    real_inner_smul_left,real_inner_smul_right]

@[expose] def crossoverConeOrbitalGaussianShiftWeight {k : ℕ} (T : ℝ) (x y : V[k]) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(∑ i, (x i)^2)/(2*T)) *
    ginibreOrbitalRealIntegral y (fun i ↦ x i/T))

theorem measurable_crossoverConeOrbitalGaussianShiftWeight {k : ℕ} (T : ℝ) (x : V[k]) :
    Measurable (crossoverConeOrbitalGaussianShiftWeight T x) := by
  unfold crossoverConeOrbitalGaussianShiftWeight
  exact ((measurable_ginibreOrbitalRealIntegral _).const_mul _).ennreal_ofReal

set_option maxHeartbeats 2200000 in
theorem crossoverConeAdditiveGaussianShiftWeight_orbital {k : ℕ} {T : ℝ}
    (hT : 0<T) (x y : V[k]) (v : U[k]) :
    crossoverConeAdditiveGaussianShiftWeight T x
      (ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*y i),v)) =
      crossoverConeOrbitalGaussianShiftWeight T x y := by
  let r := (Real.sqrt T)⁻¹
  let a : V[k] := r • x
  let b : V[k] := r • y
  let A (u : U[k]) := ginibreHermitianOrbitalReadout (a,u)
  let B := ginibreHermitianOrbitalReadout (b,v)
  let H := complexUnitaryHaar (Fin k)
  let c := Real.exp (-(∑ i, (x i)^2)/(2*T))
  let f (u : U[k]) := Real.exp ⟪A u,B⟫
  have hA : Continuous A := continuous_ginibreHermitianOrbitalReadout.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous f := Real.continuous_exp.comp (hA.inner continuous_const)
  have hfi : Integrable f H := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN (u : U[k]) : ‖A u‖^2 = (∑ i, (x i)^2)/T := by
    have h := norm_sq_ginibreHermitianOrbital_frequency _
      (isHermitian_ginibreHermitianOrbitalMatrix a u) u a rfl
    change ‖A u‖^2 = ∑ i, (a i)^2 at h
    rw [h]
    simp only [a,Pi.smul_apply,smul_eq_mul,r,mul_pow,inv_pow,Real.sq_sqrt hT.le,← Finset.mul_sum,
      div_eq_inv_mul]
  have hW (u : U[k]) : ENNReal.ofReal (Real.exp (⟪B,A u⟫-‖A u‖^2/2)) =
      ENNReal.ofReal c * ENNReal.ofReal (f u) := by
    rw [hN u,show ⟪B,A u⟫ = ⟪A u,B⟫ from real_inner_comm (A u) B]
    unfold f c
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    have hExp : ⟪A u,B⟫-(∑ i, (x i)^2)/T/2 = -(∑ i, (x i)^2)/(2*T)+⟪A u,B⟫ := by
      field_simp [hT.ne']; ring
    rw [hExp]
  have hAng : (∫ u, f u ∂H) = ginibreOrbitalRealIntegral y (fun i ↦ x i/T) := by
    unfold f A B
    rw [integral_exp_inner_ginibreHermitianOrbitalReadout a b v]
    rw [ginibreOrbitalRealIntegral_symm a b]
    change ginibreOrbitalRealIntegral (r • y) (r • x) = _
    rw [ginibreOrbitalRealIntegral_smul_move,smul_smul]
    congr 1
    funext i
    change (r*r)*x i = x i/T
    unfold r
    rw [← pow_two,inv_pow,Real.sq_sqrt hT.le,div_eq_inv_mul]
  change (∫⁻ u, ENNReal.ofReal (Real.exp (⟪B,A u⟫-‖A u‖^2/2)) ∂H) =
    ENNReal.ofReal (c*ginibreOrbitalRealIntegral y (fun i ↦ x i/T))
  simp_rw [hW]
  rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ ↦ Real.exp_nonneg _),hAng,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

end NHBandPoisson

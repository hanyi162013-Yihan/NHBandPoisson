module

public import NHBandPoisson.CrossoverConeAdditiveGaussianTransition
public import NHBandPoisson.EuclideanGaussianDensity

/-! Completing the square gives the density of a shifted standard
Gaussian. Averaging the shift over its Haar orbit preserves this exact
density description. -/

public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

theorem map_add_stdGaussian_euclidean_eq_withDensity {I : Type*} [Fintype I]
    (a : EuclideanSpace ℝ I) :
    (stdGaussian (EuclideanSpace ℝ I)).map (fun x ↦ a+x) =
      (stdGaussian (EuclideanSpace ℝ I)).withDensity (fun y ↦ ENNReal.ofReal (Real.exp (⟪y,a⟫-‖a‖^2/2))) := by
  let E := EuclideanSpace ℝ I
  let C := (Real.sqrt (2*Real.pi))⁻¹ ^ Fintype.card I
  let v := (volume : Measure E)
  let F (x : E) := a+x
  let w (y : E) := ENNReal.ofReal (C*Real.exp (-‖y‖^2/2))
  let g (y : E) := ENNReal.ofReal (C*Real.exp (-‖y-a‖^2/2))
  let r (y : E) := ENNReal.ofReal (Real.exp (⟪y,a⟫-‖a‖^2/2))
  have hF : Measurable F := (continuous_const.add continuous_id).measurable
  have hw : Measurable w := by unfold w; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hFer : v.map F = v := map_add_left_eq_self v a
  have hComp : (fun x ↦ g (F x)) = w := by
    funext x
    unfold g w F
    rw [add_comm a x,add_sub_cancel_right]
  have hMul : g = w*r := by
    funext y
    change ENNReal.ofReal (C*Real.exp (-‖y-a‖^2/2)) =
      ENNReal.ofReal (C*Real.exp (-‖y‖^2/2))*ENNReal.ofReal (Real.exp (⟪y,a⟫-‖a‖^2/2))
    have hExp : -‖y-a‖^2/2 = -‖y‖^2/2+(⟪y,a⟫-‖a‖^2/2) := by
      rw [norm_sub_sq_real]
      ring
    rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.exp_add,hExp]
  have hStd : stdGaussian E = v.withDensity w := by
    simpa only [E,v,w,C,EuclideanSpace.real_norm_sq_eq] using
      (stdGaussian_euclidean_eq_withDensity (I := I))
  rw [hStd]
  change (v.withDensity w).map F = (v.withDensity w).withDensity r
  calc
    _ = (v.withDensity (fun x ↦ g (F x))).map F := by rw [hComp]
    _ = v.withDensity g := by rw [map_withDensity_comp_measurable v hF hg,hFer]
    _ = _ := by rw [hMul,withDensity_mul _ hw hr]

@[expose] def crossoverConeAdditiveGaussianShiftWeight {k : ℕ} (T : ℝ) (x : V[k]) (y : E[k]) : ℝ≥0∞ :=
  ∫⁻ u : U[k],
    let a := ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),u)
    ENNReal.ofReal (Real.exp (⟪y,a⟫-‖a‖^2/2)) ∂complexUnitaryHaar (Fin k)

private theorem continuous_crossoverConeAdditiveGaussianShiftIntegrand {k : ℕ} (T : ℝ) (x : V[k]) :
    Continuous (fun p : U[k] × E[k] ↦
      let a := ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),p.1)
      ENNReal.ofReal (Real.exp (⟪p.2,a⟫-‖a‖^2/2))) := by
  let A (u : U[k]) := ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),u)
  have hA : Continuous A := continuous_ginibreHermitianOrbitalReadout.comp
    (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun p : U[k] × E[k] ↦ A p.1) := hA.comp continuous_fst
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_snd.inner hc).sub ((hc.norm.pow 2).div_const 2)))

theorem measurable_crossoverConeAdditiveGaussianShiftWeight {k : ℕ} (T : ℝ) (x : V[k]) :
    Measurable (crossoverConeAdditiveGaussianShiftWeight T x) :=
  (continuous_crossoverConeAdditiveGaussianShiftIntegrand T x).measurable.lintegral_prod_left'

set_option maxHeartbeats 2000000 in
theorem crossoverConeAdditiveGaussianFromSpectrum_eq_withDensity {k : ℕ} (T : ℝ) (x : V[k]) :
    crossoverConeAdditiveGaussianFromSpectrum T x =
      (stdGaussian E[k]).withDensity (crossoverConeAdditiveGaussianShiftWeight T x) := by
  let H := complexUnitaryHaar (Fin k)
  let γ := stdGaussian E[k]
  let A (u : U[k]) := ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),u)
  let D (u : U[k]) (y : E[k]) := ENNReal.ofReal (Real.exp (⟪y,A u⟫-‖A u‖^2/2))
  let W := crossoverConeAdditiveGaussianShiftWeight T x
  let F (p : U[k] × E[k]) := A p.1+p.2
  have hA : Continuous A := continuous_ginibreHermitianOrbitalReadout.comp
    (continuous_const.prodMk continuous_id)
  have hF : Measurable F := ((hA.comp continuous_fst).add continuous_snd).measurable
  have hD : Measurable (uncurry D) := (continuous_crossoverConeAdditiveGaussianShiftIntegrand T x).measurable
  have hW : Measurable W := measurable_crossoverConeAdditiveGaussianShiftWeight T x
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ y, f y ∂(H.prod γ).map F) = ∫⁻ y, f y ∂γ.withDensity W
  rw [lintegral_map hf hF]
  change (∫⁻ p, (f ∘ F) p ∂H.prod γ) = _
  rw [lintegral_prod _ (hf.comp hF).aemeasurable,lintegral_withDensity_eq_lintegral_mul _ hW hf]
  calc
    _ = ∫⁻ u, ∫⁻ y, D u y*f y ∂γ ∂H := by
      apply lintegral_congr
      intro u
      have ha : Measurable (fun y : E[k] ↦ A u+y) := measurable_const.add measurable_id
      change (∫⁻ y, f (A u+y) ∂γ) = ∫⁻ y, D u y*f y ∂γ
      rw [← lintegral_map hf ha,map_add_stdGaussian_euclidean_eq_withDensity]
      change (∫⁻ y, f y ∂γ.withDensity (D u)) = _
      exact lintegral_withDensity_eq_lintegral_mul γ (Measurable.of_uncurry_left hD) hf
    _ = ∫⁻ y, ∫⁻ u, D u y*f y ∂H ∂γ :=
      lintegral_lintegral_swap (f := fun u y ↦ D u y*f y) (hD.mul (hf.comp measurable_snd)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      change (∫⁻ u, D u y*f y ∂H) = (∫⁻ u, D u y ∂H)*f y
      exact lintegral_mul_const _ (Measurable.of_uncurry_right hD)

end NHBandPoisson
